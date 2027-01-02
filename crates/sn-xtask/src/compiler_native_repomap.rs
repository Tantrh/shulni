//! Embedded strict ISO `C11 ∩ C23` `repo-map` CLI handler (`ADR-0009`).

use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

/// Native `repo-map [--json] [--seed <path>]... [--max-tokens <u64>] <paths>...` CLI handler
/// with zero-float integer PageRank and token-budgeted binary-search packing.
pub(crate) const REPOMAP_C_SRC: &str = concat!(
    "#define S0_RM_RANK_SCALE 1000000ULL\n",
    "#define S0_RM_DAMPING_NUM 85ULL\n",
    "#define S0_RM_DAMPING_DEN 100ULL\n",
    "#define S0_RM_RANK_ITERS 16u\n",
    "#define S0_RM_DEF_MAX_TOKENS 2000ULL\n",
    "#define S0_RM_MAX_FILES 1024u\n",
    "#define S0_RM_MAX_DEPTH 32u\n",
    "#define S0_RM_MAX_WALK 65536u\n",
    "#define S0_RM_MAX_SYMS 4096u\n",
    "#define S0_RM_MAX_CALLEES 64u\n",
    "\n",
    "typedef struct {\n",
    "    char file[S0_MAX_PATH];\n",
    "    size_t fn_index;\n",
    "    char handle[32];\n",
    "    char name[S0_MAX_STEM];\n",
    "    int is_pub;\n",
    "    uint64_t score;\n",
    "    char dep_env_hash[16];\n",
    "    S0FxBuf sig;\n",
    "    char callees[S0_RM_MAX_CALLEES][S0_MAX_STEM];\n",
    "    size_t callee_cnt;\n",
    "} S0RmSym;\n",
    "\n",
    "typedef struct {\n",
    "    char **files;\n",
    "    size_t file_cnt;\n",
    "    size_t file_cap;\n",
    "    char **degraded;\n",
    "    size_t deg_cnt;\n",
    "    size_t deg_cap;\n",
    "    S0RmSym *syms;\n",
    "    size_t sym_cnt;\n",
    "    size_t sym_cap;\n",
    "} S0RmState;\n",
    "\n",
    "static int s0_rm_cmp_cstr(const void *a, const void *b) {\n",
    "    const char *const *sa = (const char *const *)a;\n",
    "    const char *const *sb = (const char *const *)b;\n",
    "    return strcmp(*sa, *sb);\n",
    "}\n",
    "\n",
    r#"
/* Match ir.rs::lower_and_check. Keep all 64 hex digits until presentation.
 * A missing digest means the native front end could not represent the IR. */
typedef struct {
    char name[S0_MAX_STEM];
    char sig[65], dep[65];
    S0FxBuf external;
    S0GraphStrList parts;
} S0RmFn;

static int s0_rm_attrs(S0FxBuf *b, const srx_parse__AstBuf_t *a, uint32_t i) {
    const char *names[] = {"allow_secret", "crypto_leaf", "no_trap", "trusted_extern"};
    int flags[] = {a->fn_is_allow_secret[i], a->fn_is_crypto_leaf[i],
                   a->fn_is_no_trap[i], a->fn_is_trusted_extern[i]};
    size_t k, start = b->len;
    for (k = 0; k < 4; ++k) {
        if (!flags[k]) continue;
        if ((b->len != start && !s0_fx_puts(b, ",")) || !s0_fx_puts(b, names[k])) return 0;
    }
    return 1;
}

typedef struct { const char *name, *mangled; uint32_t size; } S0RmScalar;
static const S0RmScalar s0_rm_scalars[] = {
    {"U8","u8",1}, {"U16","u16",2}, {"U32","u32",4}, {"U64","u64",8},
    {"I8","i8",1}, {"I16","i16",2}, {"I32","i32",4}, {"I64","i64",8},
    {"Bool","bool",1}, {"Str","str",16}, {"Bytes","bytes",16}, {"Unit","unit",0},
    {"F32","f32",4}, {"F64","f64",8}, {"Secret","secret",8}, {"LockGuard","lock_guard",8}
};

static int s0_rm_ty(S0FxBuf *b, const char *s, size_t n, uint32_t wrap, uint32_t err) {
    size_t k;
    if (wrap == 3u) return s0_fx_puts(b, "secret");
    if (wrap == 2u && !s0_fx_puts(b, "opt_")) return 0;
    if (wrap == 1u && !s0_fx_puts(b, "res_")) return 0;
    for (k = 0; k < sizeof(s0_rm_scalars)/sizeof(*s0_rm_scalars); ++k) {
        const S0RmScalar *sc = &s0_rm_scalars[k];
        if (n == strlen(sc->name) && !memcmp(s, sc->name, n)) {
            s = sc->mangled; n = strlen(s);
            break;
        }
    }
    if (!s0_fx_put_mem(b, s, n)) return 0;
    if (wrap != 1u) return 1;
    return err >= 1u && err <= 9u && s0_fx_puts(b, "_") && s0_fx_puts(b, s0_rm_scalars[err-1u].mangled);
}


typedef struct {
    uint32_t at, len, size, align;
    uint64_t hash;
    S0FxBuf fingerprint;
} S0RmType;

/* Native fields retain the type token hash. Resolve the type in declaration
 * dependency order so forward references have the same offsets as Rust IR. */
static int s0_rm_layout(const srx_parse__AstBuf_t *a, const char *s,
                        S0RmType *types, size_t index, S0FxBuf *fields) {
    const int en = index >= a->sd_count;
    size_t i = en ? index - a->sd_count : index, j, k;
    uint32_t num = en ? a->en_v_cnt[i] : a->sd_f_cnt[i];
    S0RmType *t = &types[index];
    S0FxBuf *b = &t->fingerprint;
    uint32_t size = 0, align = en ? 4u : 1u;
    fields->len = 0;
    for (j = 0; j < num; ++j) {
        uint32_t p = (en ? a->en_v_st[i] : a->sd_f_st[i]) + (uint32_t)j;
        uint32_t at = en ? a->ev_name_st[p] : a->sf_name_st[p];
        uint32_t ln = en ? a->ev_name_ln[p] : a->sf_name_ln[p];
        uint64_t hash = en ? a->ev_pty_h[p] : a->sf_ty_h[p];
        uint32_t arr = en ? 0u : a->sf_arr_len[p], sz = 0, al = 0;
        if ((j && !s0_fx_puts(fields, ",")) || !s0_fx_put_mem(fields, s + at, ln) ||
            !s0_fx_puts(fields, ":")) return 0;
        if (en && !a->ev_has_payload[p]) {
            if (!s0_fx_puts(fields, "none")) return 0;
            continue;
        }
        if (arr && !s0_fx_puts(fields, "arr_")) return 0;
        if (en ? a->ev_pty_is_secret[p] : a->sf_is_secret[p]) {
            if (!s0_fx_puts(fields, "secret")) return 0;
            sz = al = 8u;
        }
        for (k = 0; !al && k < sizeof(s0_rm_scalars)/sizeof(*s0_rm_scalars); ++k) {
            const S0RmScalar *sc = &s0_rm_scalars[k];
            if (hash != s0_m61_hash_cstr(sc->name, strlen(sc->name))) continue;
            if (!s0_fx_puts(fields, sc->mangled)) return 0;
            sz = sc->size;
            al = sz == 16u ? 4u : (sz ? sz : 1u);
        }
        for (k = 0; !al && k < a->sd_count + a->en_count; ++k) {
            if (types[k].hash != hash) continue;
            if (!types[k].align) return -1;
            if (!s0_fx_put_mem(fields, s + types[k].at, types[k].len)) return 0;
            sz = types[k].size; al = types[k].align;
        }
        if (!al) return 0;
        if (al > align) align = al;
        if (en) {
            if (sz > size) size = sz;
        } else {
            if (arr && (!s0_fx_puts(fields, "_") || !s0_fx_put_u64(fields, arr))) return 0;
            if (size > UINT32_MAX - al) return 0;
            size = s0_align_up_u32(size, al);
            if (!s0_fx_puts(fields, ":") || !s0_fx_put_u64(fields, size)) return 0;
            if ((uint64_t)sz * (arr ? arr : 1u) > UINT32_MAX - size) return 0;
            size += sz * (arr ? arr : 1u);
        }
    }
    if (size > UINT32_MAX - 2u * align) return 0;
    if (en && !a->en_is_tagged[i]) size = align = 8u;
    else if (en) size += align;
    t->align = align;
    t->size = size ? s0_align_up_u32(size, align) : 1u;
    return s0_fx_puts(b, en ? "enum:" : "struct:") && s0_fx_put_mem(b, s + t->at, t->len) &&
        s0_fx_puts(b, ":") && s0_fx_put_u64(b, t->size) && s0_fx_puts(b, ":") &&
        s0_fx_put_u64(b, align) && s0_fx_puts(b, ":") && s0_fx_put_mem(b, fields->data, fields->len);
}

static int s0_rm_types(const srx_parse__AstBuf_t *a, const char *s, S0RmFn *f, S0FxBuf *buf) {
    size_t n = a->sd_count + a->en_count, i, j, k, left = n;
    S0RmType *types = calloc(n, sizeof(*types));
    int ok = 0;
    if (!types) return 0;
    for (i = 0; i < n; ++i) {
        int en = i >= a->sd_count;
        j = en ? i - a->sd_count : i;
        types[i].hash = en ? a->en_name_h[j] : a->sd_name_h[j];
        types[i].at = en ? a->en_name_st[j] : a->sd_name_st[j];
        types[i].len = en ? a->en_name_ln[j] : a->sd_name_ln[j];
    }
    while (left) {
        size_t prev = left;
        for (i = 0; i < n; ++i) {
            int status;
            if (types[i].align) continue;
            status = s0_rm_layout(a, s, types, i, buf);
            if (!status) goto done;
            if (status > 0) --left;
        }
        if (left == prev) goto done;
    }
    for (i = 0; i < a->fn_count; ++i) {
        for (j = 0; j < n; ++j) {
            uint64_t h = types[j].hash;
            int used = a->fn_ret_ty_h[i] == h;
            for (k = 0; !used && k < a->fn_p_cnt[i]; ++k) used = a->p_ty_h[a->fn_p_st[i]+k] == h;
            for (k = 0; !used && k < a->fn_s_cnt[i]; ++k) used = a->st_ty_h[a->fn_s_st[i]+k] == h;
            if (used && !s0_graph_push_str(&f[i].parts, (const unsigned char *)types[j].fingerprint.data,
                                           types[j].fingerprint.len)) goto done;
        }
    }
    for (k = 0; k < a->ex_count; ++k) {
        if (a->ex_kind[k] != 7u && a->ex_kind[k] != 10u) continue;
        for (i = 0; i+1 < a->fn_count && a->fn_name_st[i+1] <= a->ex_name_st[k]; ++i) {}
        for (j = 0; j < n; ++j) {
            if (types[j].hash == a->ex_name_h[k] &&
                !s0_graph_push_str(&f[i].parts, (const unsigned char *)types[j].fingerprint.data,
                                   types[j].fingerprint.len)) goto done;
        }
    }
    ok = 1;
done:
    for (i = 0; i < n; ++i) s0_fx_buf_free(&types[i].fingerprint);
    free(types);
    return ok;
}
/* Contract expressions use the token and expression kinds from parse.sn. */
static int s0_rm_expr(S0FxBuf *b, const char *s, const srx_parse__AstBuf_t *a,
                      uint32_t id, unsigned depth) {
    static const char *const ops[] = {"==","!=","<","<=",">",">=","+","-","*","/","%","&&","||"};
    uint32_t k, op, l, r;
    const char *name = NULL;
    if (id >= a->ex_count || depth > 128u) return 0;
    k = a->ex_kind[id]; op = a->ex_op[id]; l = a->ex_lhs[id]; r = a->ex_rhs[id];
    if (k == 1u) return s0_fx_puts(b, "int:") && s0_fx_put_u64(b, a->ex_val[id]);
    if (k == 2u) return s0_fx_puts(b, a->ex_val[id] ? "bool:1" : "bool:0");
    if (k == 3u || k == 4u) {
        uint32_t j;
        if (!s0_fx_puts(b, k == 3u ? "id:" : "call:") ||
            !s0_fx_put_mem(b, s + a->ex_name_st[id], a->ex_name_ln[id])) return 0;
        if (k == 3u) return 1;
        if (!s0_fx_puts(b, "<>(")) return 0;
        for (j = 0; j < a->ex_argc[id]; ++j) {
            if (l + j >= a->ca_count || (j && !s0_fx_puts(b, ",")) ||
                !s0_rm_expr(b, s, a, a->ca_expr[l+j], depth+1u)) return 0;
        }
        return s0_fx_puts(b, ")");
    }
    if (k == 9u) return s0_fx_puts(b, "idx:(") && s0_rm_expr(b, s, a, l, depth+1u) &&
        s0_fx_puts(b, ")[") && s0_rm_expr(b, s, a, r, depth+1u) && s0_fx_puts(b, "]");
    if (k != 5u && k != 12u) return 0;
    if (op >= 22u && op <= 34u) name = ops[op-22u];
    if (op == 19u) name = "!";
    if (op == 50u) name = "&";
    if (op == 51u) name = "~";
    if (op == 57u) name = "|";
    if (op == 58u) name = "^";
    if (op == 59u) name = "<<";
    if (op == 60u) name = ">>";
    return name && s0_fx_puts(b, k == 5u ? "bin:" : "un:") && s0_fx_puts(b, name) &&
        s0_fx_puts(b, "(") && s0_rm_expr(b, s, a, l, depth+1u) &&
        (k == 12u || (s0_fx_puts(b, ",") && s0_rm_expr(b, s, a, r, depth+1u))) && s0_fx_puts(b, ")");
}

static int s0_rm_signature(S0FxBuf *b, const char *s, const srx_parse__AstBuf_t *a,
                           uint32_t i, S0RmFn *f) {
    char contract[65];
    uint32_t j;
    int ext = a->fn_is_extern[i];
    b->len = 0;
    if (!s0_fx_puts(b, "attrs=") || !s0_rm_attrs(b, a, i) || !s0_fx_puts(b, "|")) return 0;
    for (j = 0; j < a->fn_req_cnt[i]; ++j) {
        uint32_t r = a->fn_req_st[i] + j;
        if ((j && !s0_fx_puts(b, ";")) || !s0_fx_puts(b, a->req_is_ensures[r] ? "ens:" : "req:") ||
            !s0_rm_expr(b, s, a, a->req_cond[r], 0u)) return 0;
        if (a->req_has_else[r] && (!s0_fx_puts(b, "|else:") ||
            !s0_rm_expr(b, s, a, a->req_else[r], 0u))) return 0;
    }
    s0_sha256_hex_buf((const uint8_t *)b->data, b->len, contract);
    b->len = 0;
    if (ext) {
        if (!s0_fx_puts(b, "ext:")) return 0;
    } else if (!s0_fx_puts(b, a->fn_is_pub[i] ? "pub=true|attrs=" : "pub=false|attrs=") ||
               !s0_rm_attrs(b, a, i) || !s0_fx_puts(b, "|name=")) return 0;
    if (!s0_fx_puts(b, f->name) || !s0_fx_puts(b, ext ? ":(" : "|params=[")) return 0;
    for (j = 0; j < a->fn_p_cnt[i]; ++j) {
        uint32_t p = a->fn_p_st[i] + j;
        if ((j && !s0_fx_puts(b, ",")) || !s0_fx_put_mem(b, s + a->p_name_st[p], a->p_name_ln[p]) ||
            !s0_fx_puts(b, ":")) return 0;
        if (a->p_ref_kind[p] && !s0_fx_puts(b, a->p_ref_kind[p] == 2u ? "ref_mut_" : "ref_")) return 0;
        if (a->p_arr_len[p] && !s0_fx_puts(b, "arr_")) return 0;
        if (!s0_rm_ty(b, s + a->p_ty_st[p], a->p_ty_ln[p], a->p_wrap[p], a->p_err[p])) return 0;
        if (a->p_arr_len[p] && (!s0_fx_puts(b, "_") || !s0_fx_put_u64(b, a->p_arr_len[p]))) return 0;
    }
    if (!s0_fx_puts(b, ext ? ")->" : "]|ret=")) return 0;
    if (!a->fn_has_ret[i]) {
        if (!s0_fx_puts(b, "unit")) return 0;
    } else if (!s0_rm_ty(b, s + a->fn_ret_ty_st[i], a->fn_ret_ty_ln[i],
                         a->fn_ret_wrap[i], a->fn_ret_err[i])) return 0;
    if (!s0_fx_puts(b, ext ? ":" : "|eff=") || !s0_fx_put_u64(b, a->fn_eff_mask[i])) return 0;
    if (ext) return s0_fx_puts(b, ":") && s0_rm_attrs(b, a, i) &&
                    s0_fx_put_mem(&f->external, b->data, b->len);
    if (!s0_fx_puts(b, "|contract=") || !s0_fx_puts(b, contract)) return 0;
    s0_sha256_hex_buf((const uint8_t *)b->data, b->len, f->sig);
    return 1;
}

static int s0_rm_by_name(const void *p, const void *q) {
    return strcmp((*(S0RmFn *const *)p)->name, (*(S0RmFn *const *)q)->name);
}

/* Direct edges use bit 0, reachability uses bit 1. A cycle contributes
 * exactly one digest of its members' signatures in name order. */
static int s0_rm_digest(S0RmFn *f, size_t n, const unsigned char *edges, size_t i) {
    S0GraphStrList parts = f[i].parts;
    memset(&f[i].parts, 0, sizeof(f[i].parts));
    S0FxBuf part = {0};
    S0Sha256 ctx;
    S0RmFn **members = NULL;
    size_t count = 0, j;
    int ok = 0;
    if (edges[i*n+i]) {
        char cycle[65];
        members = calloc(n, sizeof(*members));
        if (!members) goto done;
        for (j = 0; j < n; ++j) {
            if (edges[i*n+j] && edges[j*n+i]) members[count++] = &f[j];
        }
        qsort(members, count, sizeof(*members), s0_rm_by_name);
        s0_sha256_init(&ctx);
        for (j = 0; j < count; ++j) s0_sha256_update_str(&ctx, members[j]->sig);
        s0_sha256_hex_finish(&ctx, cycle);
        if (!s0_fx_puts(&part, "cycle:") || !s0_fx_puts(&part, cycle) ||
            !s0_graph_push_str(&parts, (const unsigned char *)part.data, part.len)) goto done;
    }
    for (j = 0; j < n; ++j) {
        if (!(edges[i*n+j] & 1u) || edges[j*n+i]) continue;
        if (f[j].external.len) {
            if (!s0_graph_push_str(&parts, (const unsigned char *)f[j].external.data,
                                   f[j].external.len)) goto done;
            continue;
        }
        part.len = 0;
        if (!s0_fx_puts(&part, "fn:") || !s0_fx_puts(&part, f[j].name) ||
            !s0_fx_puts(&part, ":") || !s0_fx_puts(&part, f[j].sig) ||
            !s0_fx_puts(&part, ":") || !s0_fx_puts(&part, f[j].dep) ||
            !s0_graph_push_str(&parts, (const unsigned char *)part.data, part.len)) goto done;
    }
    if (parts.count > 1) qsort(parts.items, parts.count, sizeof(*parts.items), s0_rm_cmp_cstr);
    s0_sha256_init(&ctx);
    for (j = 0; j < parts.count; ++j) {
        if (j && !strcmp(parts.items[j], parts.items[j-1])) continue;
        if (j) s0_sha256_update_str(&ctx, "|");
        s0_sha256_update_str(&ctx, parts.items[j]);
    }
    s0_sha256_hex_finish(&ctx, f[i].dep);
    ok = 1;
done:
    free(members);
    s0_graph_free_str_list(&parts);
    s0_fx_buf_free(&part);
    return ok;
}

/* A parsed file still contributes symbols when semantic checks fail. */
typedef enum { S0_RM_UNPARSED, S0_RM_UNCHECKED, S0_RM_CHECKED, S0_RM_OOM } S0RmStatus;

static S0RmStatus s0_rm_check_file(const char *s, size_t len, srx_parse__AstBuf_t *a) {
    S0RmStatus status = S0_RM_OOM;
    srx_lex__SrcBuf_t *src = calloc(1u, sizeof(*src));
    srx_lex__TokBuf_t *toks = calloc(1u, sizeof(*toks));
    if (!src || !toks) goto done;
    status = S0_RM_UNPARSED;
    if (len >= sizeof(src->bytes)) goto done;
    memcpy(src->bytes, s, len);
    src->len = (uint32_t)len;
    if (sn_lex__lex_all(src, toks) || sn_parse__parse_module(toks, a)) goto done;
    status = sn_check__check_module(a) ? S0_RM_UNCHECKED : S0_RM_CHECKED;
done:
    free(toks); free(src);
    return status;
}

static void s0_rm_dep_hashes(const char *s, size_t len, const srx_parse__AstBuf_t *a, S0RmSym *syms, size_t count) {
    S0RmFn *f = NULL;
    S0FxBuf buf = {0};
    unsigned char *edges = NULL;
    size_t n, i, j, k, pass;
    if (!a->fn_count) return;
    n = a->fn_count;
    f = calloc(n, sizeof(*f));
    edges = calloc(n, n);
    if (!f || !edges) goto done;
    if ((a->sd_count || a->en_count) && !s0_rm_types(a, s, f, &buf)) goto done;
    for (i = 0; i < n; ++i) {
        if (a->fn_name_ln[i] >= sizeof(f[i].name) || a->fn_gen_ord[i]) goto done;
        if (a->fn_name_st[i] > len || a->fn_name_ln[i] > len - a->fn_name_st[i]) goto done;
        memcpy(f[i].name, s + a->fn_name_st[i], a->fn_name_ln[i]);
        if (!s0_rm_signature(&buf, s, a, (uint32_t)i, &f[i])) goto done;
    }
    /* Assign parsed calls, including fallback expressions, by source position.
     * The ranking scanner limits callee count, so do not reuse its list here. */
    for (k = 0; k < a->ex_count; ++k) {
        uint32_t at = a->ex_name_st[k];
        if (a->ex_kind[k] != 4u || at < a->fn_name_st[0]) continue;
        for (i = 0; i + 1 < n && a->fn_name_st[i+1] <= at; ++i) {}
        for (j = 0; j < n; ++j) {
            if (i != j && a->fn_name_ln[j] == a->ex_name_ln[k] &&
                !memcmp(s + at, f[j].name, a->ex_name_ln[k])) edges[i*n+j] = 1u;
        }
    }
    for (k = 0; k < n; ++k) {
        for (i = 0; i < n; ++i) {
            if (!edges[i*n+k]) continue;
            for (j = 0; j < n; ++j) if (edges[k*n+j]) edges[i*n+j] |= 2u;
        }
    }
    for (pass = 0; pass < n; ++pass) {
        int progress = 0;
        for (i = 0; i < n; ++i) {
            if (f[i].dep[0] || f[i].external.len) continue;
            for (j = 0; j < n; ++j) {
                if ((edges[i*n+j] & 1u) && !edges[j*n+i] && !f[j].dep[0] && !f[j].external.len) break;
            }
            if (j != n) continue;
            if (!s0_rm_digest(f, n, edges, i)) goto done;
            progress = 1;
        }
        if (!progress) break;
    }
    for (k = 0; k < count; ++k) {
        for (i = 0; i < n; ++i) {
            if (strcmp(syms[k].name, f[i].name) == 0) {
                memcpy(syms[k].dep_env_hash, f[i].dep, 12u);
                syms[k].dep_env_hash[12] = '\0';
                break;
            }
        }
    }
done:
    if (f) for (i = 0; i < n; ++i) s0_fx_buf_free(&f[i].external);
    if (f) for (i = 0; i < n; ++i) s0_graph_free_str_list(&f[i].parts);
    s0_fx_buf_free(&buf);
    free(edges); free(f);
}
"#,
    "static int s0_rm_cmp_sym(const void *a, const void *b) {\n",
    "    const S0RmSym *sa = (const S0RmSym *)a;\n",
    "    const S0RmSym *sb = (const S0RmSym *)b;\n",
    "    int fc = 0;\n",
    "    if (sa->score > sb->score) return -1;\n",
    "    if (sa->score < sb->score) return 1;\n",
    "    fc = strcmp(sa->file, sb->file);\n",
    "    if (fc != 0) return fc;\n",
    "    if (sa->fn_index < sb->fn_index) return -1;\n",
    "    if (sa->fn_index > sb->fn_index) return 1;\n",
    "    return 0;\n",
    "}\n",
    "\n",
    "static int s0_rm_ends_with_sn(const char *p) {\n",
    "    size_t n = strlen(p);\n",
    "    return n > 3u && strcmp(p + n - 3u, \".sn\") == 0;\n",
    "}\n",
    "\n",
    "static int s0_rm_push_str(char ***arr, size_t *cnt, size_t *cap, const char *s) {\n",
    "    char *dup = NULL;\n",
    "    size_t n = strlen(s);\n",
    "    if (*cnt >= *cap) {\n",
    "        size_t nc = *cap ? *cap * 2u : 16u;\n",
    "        char **na = (char **)realloc(*arr, nc * sizeof(char *));\n",
    "        if (!na) return 0;\n",
    "        *arr = na; *cap = nc;\n",
    "    }\n",
    "    dup = (char *)malloc(n + 1u);\n",
    "    if (!dup) return 0;\n",
    "    memcpy(dup, s, n + 1u);\n",
    "    (*arr)[(*cnt)++] = dup;\n",
    "    return 1;\n",
    "}\n",
    "\n",
    "static void s0_rm_free_strs(char **arr, size_t cnt) {\n",
    "    size_t i = 0u;\n",
    "    for (i = 0u; i < cnt; ++i) free(arr[i]);\n",
    "    free(arr);\n",
    "}\n",
    "\n",
    "static void s0_rm_to_posix(const char *src, char *dst, size_t cap) {\n",
    "    size_t i = 0u;\n",
    "    if (!dst || cap == 0u) return;\n",
    "    while (src[i] != '\\0' && i + 1u < cap) {\n",
    "        dst[i] = (src[i] == '\\\\') ? '/' : src[i];\n",
    "        ++i;\n",
    "    }\n",
    "    dst[i] = '\\0';\n",
    "}\n",
    "\n",
    r#"
static void s0_rm_free_state(S0RmState *st) {
    size_t i;
    s0_rm_free_strs(st->files, st->file_cnt);
    s0_rm_free_strs(st->degraded, st->deg_cnt);
    for (i = 0; i < st->sym_cnt; ++i) s0_fx_buf_free(&st->syms[i].sig);
    free(st->syms);
}

/* Only compare normalized identities. Keep the original nofollow path for I/O. */
static int s0_rm_absolute(const char *path, char *out) {
#ifdef _WIN32
    DWORD n = GetFullPathNameA(path, S0_MAX_PATH, out, NULL);
    DWORD i;
    if (!n || n >= S0_MAX_PATH) return 0;
    for (i = 0; i < n; ++i) if (out[i] == '\\') out[i] = '/';
#else
    size_t len = 1u;
    out[0] = '/';
    if (*path != '/') {
        if (!getcwd(out, S0_MAX_PATH)) return 0;
        len = strlen(out);
    }
    while (*path) {
        size_t n;
        while (*path == '/') ++path;
        n = strcspn(path, "/");
        if (n == 2 && !memcmp(path, "..", 2)) {
            while (len > 1 && out[len-1] != '/') --len;
            if (len > 1) --len;
        } else if (n && (n != 1 || *path != '.')) {
            if (len + n + (len > 1) >= S0_MAX_PATH) return 0;
            if (len > 1) out[len++] = '/';
            memcpy(out + len, path, n);
            len += n;
            out[len] = '\0';
            if (s0_is_system_root_symlink(out)) {
                if (len + 8u >= S0_MAX_PATH) return 0;
                memmove(out + 8, out, len);
                memcpy(out, "/private", 8);
                len += 8;
            }
        }
        path += n;
    }
    out[len] = '\0';
#endif
    return 1;
}

static int s0_rm_set_root(const char *path, char *root) {
    char parent[S0_MAX_PATH];
    if (s0_check_path_nofollow(path, 1)) return s0_rm_absolute(path, root);
    if (!s0_check_path_nofollow(path, 0)) return 0;
    s0_parent_dir(path, parent, sizeof(parent));
    return s0_rm_absolute(parent, root);
}

static void s0_rm_rel_path(const char *root, const char *path, char *out, size_t cap) {
    char abs_path[S0_MAX_PATH];
    size_t rl = strlen(root);
    if (rl && s0_rm_absolute(path, abs_path) && !strncmp(abs_path, root, rl) &&
        (abs_path[rl] == '/' || root[rl-1] == '/')) {
        s0_copy_str(out, cap, abs_path + rl + (abs_path[rl] == '/'));
    } else {
        s0_rm_to_posix(path, out, cap);
    }
}

typedef struct { char *path; char rel[S0_MAX_PATH]; } S0RmFile;

static int s0_rm_cmp_file(const void *lhs, const void *rhs) {
    const S0RmFile *a = lhs, *b = rhs;
    int cmp = strcmp(a->rel, b->rel);
    return cmp ? cmp : strcmp(a->path, b->path);
}

static int s0_rm_dedup(const char *root, S0RmState *st) {
    size_t i, w = 0;
    S0RmFile *files;
    if (st->file_cnt < 2) return 1;
    files = calloc(st->file_cnt, sizeof(*files));
    if (!files) return 0;
    for (i = 0; i < st->file_cnt; ++i) {
        files[i].path = st->files[i];
        s0_rm_rel_path(root, files[i].path, files[i].rel, sizeof(files[i].rel));
    }
    qsort(files, st->file_cnt, sizeof(*files), s0_rm_cmp_file);
    for (i = 0; i < st->file_cnt; ++i) {
        if (i && !strcmp(files[i-1].rel, files[i].rel)) free(files[i].path);
        else st->files[w++] = files[i].path;
    }
    st->file_cnt = w;
    free(files);
    return 1;
}
"#,
    "static int s0_rm_walk_dir(const char *dir, size_t depth, size_t *visited, S0RmState *st) {\n",
    "    char **entries = NULL;\n",
    "    size_t ecnt = 0u, ecap = 0u, i = 0u;\n",
    "    char full[S0_MAX_PATH];\n",
    "    if (depth >= S0_RM_MAX_DEPTH || !s0_is_dir_nosymlink(dir)) return 1;\n",
    "#ifdef _WIN32\n",
    "    {\n",
    "        char pat[S0_MAX_PATH];\n",
    "        struct _finddata_t fd;\n",
    "        intptr_t h = -1;\n",
    "        if (!s0_join_path(pat, sizeof(pat), dir, \"*\")) return 1;\n",
    "        h = _findfirst(pat, &fd);\n",
    "        if (h == -1) return 1;\n",
    "        do {\n",
    "            if (++(*visited) > S0_RM_MAX_WALK) { _findclose(h); s0_rm_free_strs(entries, ecnt); return 1; }\n",
    "            if (strcmp(fd.name, \".\") == 0 || strcmp(fd.name, \"..\") == 0) continue;\n",
    "            if (!s0_rm_push_str(&entries, &ecnt, &ecap, fd.name)) { _findclose(h); s0_rm_free_strs(entries, ecnt); return 1; }\n",
    "        } while (_findnext(h, &fd) == 0);\n",
    "        _findclose(h);\n",
    "    }\n",
    "#else\n",
    "    {\n",
    "        DIR *dp = opendir(dir);\n",
    "        struct dirent *de = NULL;\n",
    "        if (!dp) return 1;\n",
    "        while ((de = readdir(dp)) != NULL) {\n",
    "            if (++(*visited) > S0_RM_MAX_WALK) { closedir(dp); s0_rm_free_strs(entries, ecnt); return 1; }\n",
    "            if (strcmp(de->d_name, \".\") == 0 || strcmp(de->d_name, \"..\") == 0) continue;\n",
    "            if (!s0_rm_push_str(&entries, &ecnt, &ecap, de->d_name)) { closedir(dp); s0_rm_free_strs(entries, ecnt); return 1; }\n",
    "        }\n",
    "        closedir(dp);\n",
    "    }\n",
    "#endif\n",
    "    if (ecnt > 1u) qsort(entries, ecnt, sizeof(char *), s0_rm_cmp_cstr);\n",
    "    for (i = 0u; i < ecnt; ++i) {\n",
    "        const char *name = entries[i];\n",
    "        if (!s0_join_path(full, sizeof(full), dir, name)) continue;\n",
    "        if (s0_is_symlink_path(full)) continue;\n",
    "        if (s0_is_dir_nosymlink(full)) {\n",
    "            if (strcmp(name, \"target\") == 0 || strcmp(name, \".git\") == 0 || name[0] == '.') continue;\n",
    "            if (s0_rm_walk_dir(full, depth + 1u, visited, st) != 0) { s0_rm_free_strs(entries, ecnt); return 1; }\n",
    "        } else if (s0_is_regular_file(full) && s0_rm_ends_with_sn(name)) {\n",
    "            if (st->file_cnt >= S0_RM_MAX_FILES || !s0_rm_push_str(&st->files, &st->file_cnt, &st->file_cap, full)) {\n",
    "                s0_rm_free_strs(entries, ecnt); return 1;\n",
    "            }\n",
    "        }\n",
    "    }\n",
    "    s0_rm_free_strs(entries, ecnt);\n",
    "    return 0;\n",
    "}\n",
    "\n",
    "static void s0_rm_sort_effs(const char *eff_str, char *out, size_t cap) {\n",
    "    char parts[8][24];\n",
    "    size_t pc = 0u, i = 0u, j = 0u, n = strlen(eff_str);\n",
    "    out[0] = '\\0';\n",
    "    while (i < n && pc < 8u) {\n",
    "        size_t st = 0u, en = 0u;\n",
    "        while (i < n && (eff_str[i] == ' ' || eff_str[i] == '\\t' || eff_str[i] == ',')) ++i;\n",
    "        st = i;\n",
    "        while (i < n && eff_str[i] != ',' && eff_str[i] != ' ' && eff_str[i] != '\\t') ++i;\n",
    "        en = i;\n",
    "        if (en > st) { s0_w_copy_slice(parts[pc], sizeof(parts[0]), eff_str, st, en); ++pc; }\n",
    "    }\n",
    "    for (i = 0u; i < pc; ++i) {\n",
    "        for (j = i + 1u; j < pc; ++j) {\n",
    "            if (strcmp(parts[j], parts[i]) < 0) {\n",
    "                char tmp[24];\n",
    "                s0_copy_str(tmp, sizeof(tmp), parts[i]);\n",
    "                s0_copy_str(parts[i], sizeof(parts[0]), parts[j]);\n",
    "                s0_copy_str(parts[j], sizeof(parts[0]), tmp);\n",
    "            }\n",
    "        }\n",
    "    }\n",
    "    for (i = 0u; i < pc; ++i) {\n",
    "        if (i > 0u && strlen(out) + 2u < cap) { size_t ol = strlen(out); out[ol] = ','; out[ol + 1u] = ' '; out[ol + 2u] = '\\0'; }\n",
    "        size_t ol = strlen(out), pl = strlen(parts[i]);\n",
    "        if (ol + pl + 1u < cap) { memcpy(out + ol, parts[i], pl + 1u); }\n",
    "    }\n",
    "}\n",
    "\n",
    r#"
/* The worker caches only the first eight parameters for hover queries.
 * Render the complete source span for repo-map, without fixed-size copies. */
static int s0_rm_format_sig(const char *src, const S0WItem *it, S0FxBuf *sb) {
    char eff_sorted[128];
    size_t p = it->params_start, end = it->params_end;
    int space = 0, comma = 0;
    if ((it->is_pub && !s0_fx_puts(sb, "pub ")) || !s0_fx_puts(sb, "fn ") ||
        !s0_fx_puts(sb, it->name) || !s0_fx_puts(sb, "(")) return 0;
    while (p < end) {
        size_t next = s0_skip_comment_or_str(src, end, p);
        char c = src[p];
        if (next != p) { p = next; continue; }
        ++p;
        if (isspace((unsigned char)c)) { space = 1; continue; }
        if (c == ',') { comma = 1; continue; }
        if (comma) {
            if (!s0_fx_puts(sb, ", ")) return 0;
            comma = 0;
        } else if (space && c != ':' && sb->data[sb->len-1] != '(') {
            if (!s0_fx_puts(sb, " ")) return 0;
        }
        if (!s0_fx_put_mem(sb, &c, 1)) return 0;
        space = c == ':';
    }
    s0_rm_sort_effs(it->eff_str, eff_sorted, sizeof(eff_sorted));
    return s0_fx_puts(sb, ") -> ") && s0_fx_puts(sb, it->ret_raw[0] ? it->ret_raw : "Unit") &&
        s0_fx_puts(sb, " ! {") && s0_fx_puts(sb, eff_sorted) && s0_fx_puts(sb, "}");
}
"#,
    "static void s0_rm_collect_callees(const char *text, const S0WItem *fn, S0RmSym *sym) {\n",
    "    size_t p = fn->body_start;\n",
    "    if (!fn->has_body) return;\n",
    "    while (p < fn->body_end && sym->callee_cnt < S0_RM_MAX_CALLEES) {\n",
    "        size_t sn = s0_skip_comment_or_str(text, fn->body_end, p);\n",
    "        if (sn != p) { p = sn; continue; }\n",
    "        if (s0_is_ident_char((unsigned char)text[p]) && !(text[p] >= '0' && text[p] <= '9')) {\n",
    "            size_t st = p, en = p, q = 0u, k = 0u;\n",
    "            char id[S0_MAX_STEM];\n",
    "            int dup = 0;\n",
    "            while (en < fn->body_end && s0_is_ident_char((unsigned char)text[en])) ++en;\n",
    "            q = en;\n",
    "            while (q < fn->body_end && (text[q] == ' ' || text[q] == '\\t')) ++q;\n",
    "            if (q < fn->body_end && text[q] == '(') {\n",
    "                s0_w_copy_slice(id, sizeof(id), text, st, en);\n",
    "                for (k = 0u; k < sym->callee_cnt; ++k) {\n",
    "                    if (strcmp(sym->callees[k], id) == 0) { dup = 1; break; }\n",
    "                }\n",
    "                if (!dup && id[0] != '\\0') {\n",
    "                    s0_copy_str(sym->callees[sym->callee_cnt++], S0_MAX_STEM, id);\n",
    "                }\n",
    "            }\n",
    "            p = en;\n",
    "            continue;\n",
    "        }\n",
    "        ++p;\n",
    "    }\n",
    "}\n",
    "\n",
    "static void s0_rm_compute_ranks(S0RmState *st, char **seed_rels, size_t seed_cnt) {\n",
    "    size_t n = st->sym_cnt, i = 0u, j = 0u, iter = 0u;\n",
    "    uint64_t *sw = NULL, *base = NULL, *ranks = NULL, *next = NULL, seed_sum = 0u;\n",
    "    size_t **adj = NULL, *adj_cnt = NULL;\n",
    "    if (n == 0u) return;\n",
    "    sw = (uint64_t *)calloc(n, sizeof(uint64_t));\n",
    "    base = (uint64_t *)calloc(n, sizeof(uint64_t));\n",
    "    ranks = (uint64_t *)calloc(n, sizeof(uint64_t));\n",
    "    next = (uint64_t *)calloc(n, sizeof(uint64_t));\n",
    "    adj = (size_t **)calloc(n, sizeof(size_t *));\n",
    "    adj_cnt = (size_t *)calloc(n, sizeof(size_t));\n",
    "    if (!sw || !base || !ranks || !next || !adj || !adj_cnt) goto done;\n",
    "    for (i = 0u; i < n; ++i) {\n",
    "        uint64_t w = 1ULL + (st->syms[i].is_pub ? 1ULL : 0ULL);\n",
    "        for (j = 0u; j < seed_cnt; ++j) {\n",
    "            if (strcmp(st->syms[i].file, seed_rels[j]) == 0) { w += 3ULL; break; }\n",
    "        }\n",
    "        sw[i] = w; seed_sum += w;\n",
    "    }\n",
    "    if (seed_sum == 0u) seed_sum = 1u;\n",
    "    for (i = 0u; i < n; ++i) { base[i] = (sw[i] * S0_RM_RANK_SCALE) / seed_sum; ranks[i] = base[i]; }\n",
    "    for (i = 0u; i < n; ++i) {\n",
    "        size_t *targets = NULL, tc = 0u, tcap = 0u, c = 0u, t = 0u;\n",
    "        for (c = 0u; c < st->syms[i].callee_cnt; ++c) {\n",
    "            for (t = 0u; t < n; ++t) {\n",
    "                if (t == i || strcmp(st->syms[t].name, st->syms[i].callees[c]) != 0) continue;\n",
    "                size_t k = 0u; int dup = 0;\n",
    "                for (k = 0u; k < tc; ++k) if (targets[k] == t) { dup = 1; break; }\n",
    "                if (!dup) {\n",
    "                    if (tc == tcap) {\n",
    "                        size_t ncap = tcap ? tcap * 2u : 8u;\n",
    "                        size_t *nt = (size_t *)realloc(targets, ncap * sizeof(size_t));\n",
    "                        if (!nt) break;\n",
    "                        targets = nt; tcap = ncap;\n",
    "                    }\n",
    "                    targets[tc++] = t;\n",
    "                }\n",
    "            }\n",
    "        }\n",
    "        adj[i] = targets; adj_cnt[i] = tc;\n",
    "    }\n",
    "    for (iter = 0u; iter < S0_RM_RANK_ITERS; ++iter) {\n",
    "        uint64_t tp_coeff = S0_RM_DAMPING_DEN - S0_RM_DAMPING_NUM, dang = 0u;\n",
    "        for (i = 0u; i < n; ++i) next[i] = (base[i] * tp_coeff) / S0_RM_DAMPING_DEN;\n",
    "        for (i = 0u; i < n; ++i) {\n",
    "            uint64_t share = (ranks[i] * S0_RM_DAMPING_NUM) / S0_RM_DAMPING_DEN;\n",
    "            if (adj_cnt[i] == 0u) dang += share;\n",
    "            else {\n",
    "                uint64_t per = share / (uint64_t)adj_cnt[i];\n",
    "                for (j = 0u; j < adj_cnt[i]; ++j) next[adj[i][j]] += per;\n",
    "            }\n",
    "        }\n",
    "        if (dang > 0u) {\n",
    "            for (i = 0u; i < n; ++i) next[i] += (dang * sw[i]) / seed_sum;\n",
    "        }\n",
    "        memcpy(ranks, next, n * sizeof(uint64_t));\n",
    "    }\n",
    "    for (i = 0u; i < n; ++i) st->syms[i].score = ranks[i];\n",
    "done:\n",
    "    if (adj) for (i = 0u; i < n; ++i) free(adj[i]);\n",
    "    free(adj); free(adj_cnt); free(sw); free(base); free(ranks); free(next);\n",
    "}\n",
    "\n",
    "static int s0_rm_sanitize_put(S0FxBuf *b, const char *raw, int as_json) {\n",
    "    size_t len = raw ? strlen(raw) : 0u, i = 0u, oi = 0u;\n",
    "    char *tmp = (char *)malloc(len + 32u);\n",
    "    int ok = 0;\n",
    "    if (!tmp) return 0;\n",
    "    if (!raw) { free(tmp); return as_json ? s0_fx_put_mem(b, \"\\\"\\\"\", 2u) : 1; }\n",
    "    if (!s0_scrub_k_inv_12(raw, len)) {\n",
    "        free(tmp);\n",
    "        return as_json ? s0_fx_puts(b, \"\\\"[REDACTED:K-INV-12]\\\"\") : s0_fx_puts(b, \"[REDACTED:K-INV-12]\");\n",
    "    }\n",
    "    oi = s0_strip_view((const unsigned char *)raw, len, tmp, len + 32u, 0, 0, 1);\n",
    "    for (i = 0u; i < oi; ++i) if (tmp[i] == '\\n' || tmp[i] == '\\t') tmp[i] = ' ';\n",
    "    ok = as_json ? s0_fx_put_json_str(b, tmp, oi) : s0_fx_put_mem(b, tmp, oi);\n",
    "    free(tmp);\n",
    "    return ok;\n",
    "}\n",
    "\n",
    "static int s0_rm_render_text(const S0RmState *st, size_t inc, size_t omit, S0FxBuf *out) {\n",
    "    size_t i = 0u;\n",
    "    const char *cur = \"\";\n",
    "    memset(out, 0, sizeof(*out));\n",
    "    if (!s0_fx_puts(out, \"# shulni repo-map (files=\") || !s0_fx_put_u64(out, st->file_cnt) ||\n",
    "        !s0_fx_puts(out, \" symbols=\") || !s0_fx_put_u64(out, inc) ||\n",
    "        !s0_fx_puts(out, \"/\") || !s0_fx_put_u64(out, st->sym_cnt) || !s0_fx_puts(out, \")\\n\")) return 0;\n",
    "    for (i = 0u; i < inc; ++i) {\n",
    "        const S0RmSym *s = &st->syms[i];\n",
    "        if (strcmp(s->file, cur) != 0) {\n",
    "            cur = s->file;\n",
    "            if (!s0_rm_sanitize_put(out, cur, 0) || !s0_fx_puts(out, \":\\n\")) return 0;\n",
    "        }\n",
    "        if (!s0_fx_puts(out, \"  \") || !s0_rm_sanitize_put(out, s->handle, 0) ||\n",
    "            !s0_fx_puts(out, \" \") || !s0_rm_sanitize_put(out, s->sig.data, 0) ||\n",
    "            !s0_fx_puts(out, \" [rank=\") || !s0_fx_put_u64(out, s->score) || !s0_fx_puts(out, \"]\\n\")) return 0;\n",
    "    }\n",
    "    if (omit > 0u) {\n",
    "        if (!s0_fx_puts(out, \"# omitted_symbols: \") || !s0_fx_put_u64(out, omit) || !s0_fx_puts(out, \"\\n\")) return 0;\n",
    "    }\n",
    "    return 1;\n",
    "}\n",
    "\n",
    "static int s0_rm_render_json(const S0RmState *st, size_t inc, size_t omit, uint64_t max_tok, S0FxBuf *out) {\n",
    "    size_t i = 0u;\n",
    "    memset(out, 0, sizeof(*out));\n",
    "    if (!s0_fx_puts(out, \"{\\\"schema_version\\\":1,\\\"files_scanned\\\":\") || !s0_fx_put_u64(out, st->file_cnt) ||\n",
    "        !s0_fx_puts(out, \",\\\"degraded_files\\\":[\")) return 0;\n",
    "    for (i = 0u; i < st->deg_cnt; ++i) {\n",
    "        if (i > 0u && !s0_fx_put_mem(out, \",\", 1u)) return 0;\n",
    "        if (!s0_rm_sanitize_put(out, st->degraded[i], 1)) return 0;\n",
    "    }\n",
    "    if (!s0_fx_puts(out, \"],\\\"max_tokens\\\":\") || !s0_fx_put_u64(out, max_tok) ||\n",
    "        !s0_fx_puts(out, \",\\\"total_symbols\\\":\") || !s0_fx_put_u64(out, st->sym_cnt) ||\n",
    "        !s0_fx_puts(out, \",\\\"included_symbols\\\":\") || !s0_fx_put_u64(out, inc) ||\n",
    "        !s0_fx_puts(out, \",\\\"omitted_symbols\\\":\") || !s0_fx_put_u64(out, omit) ||\n",
    "        !s0_fx_puts(out, \",\\\"symbols\\\":[\")) return 0;\n",
    "    for (i = 0u; i < inc; ++i) {\n",
    "        const S0RmSym *s = &st->syms[i];\n",
    "        if (i > 0u && !s0_fx_put_mem(out, \",\", 1u)) return 0;\n",
    "        if (!s0_fx_puts(out, \"{\\\"file\\\":\") || !s0_rm_sanitize_put(out, s->file, 1) ||\n",
    "            !s0_fx_puts(out, \",\\\"handle\\\":\") || !s0_rm_sanitize_put(out, s->handle, 1) ||\n",
    "            !s0_fx_puts(out, \",\\\"name\\\":\") || !s0_rm_sanitize_put(out, s->name, 1) ||\n",
    "            !s0_fx_puts(out, \",\\\"is_pub\\\":\") || !s0_fx_puts(out, s->is_pub ? \"true\" : \"false\") ||\n",
    "            !s0_fx_puts(out, \",\\\"score\\\":\") || !s0_fx_put_u64(out, s->score) ||\n",
    "            !s0_fx_puts(out, \",\\\"dep_env_hash\\\":\") || !s0_rm_sanitize_put(out, s->dep_env_hash, 1) ||\n",
    "            !s0_fx_puts(out, \",\\\"sig\\\":\") || !s0_rm_sanitize_put(out, s->sig.data, 1) ||\n",
    "            !s0_fx_puts(out, \"}\")) return 0;\n",
    "    }\n",
    "    return s0_fx_puts(out, \"]}\\n\");\n",
    "}\n",
    "\n",
    "static int s0_cmd_repo_map(int argc, char **argv) {\n",
    "    int json = 0, mt_set = 0, i = 0, rc = 0;\n",
    "    uint64_t max_tokens = S0_RM_DEF_MAX_TOKENS;\n",
    "    char *seeds[64]; size_t seed_cnt = 0u;\n",
    "    char *seed_rels[64]; size_t seed_rel_cnt = 0u;\n",
    "    const char *inputs[64]; size_t in_cnt = 0u;\n",
    "    char root[S0_MAX_PATH];\n",
    "    size_t visited = 0u;\n",
    "    S0RmState st;\n",
    "    srx_parse__AstBuf_t *ast = NULL;\n",
    "    S0FxBuf out;\n",
    "    memset(&st, 0, sizeof(st)); memset(&out, 0, sizeof(out)); root[0] = '\\0';\n",
    "    for (i = 2; i < argc; ++i) {\n",
    "        const char *a = argv[i];\n",
    "        if (strcmp(a, \"--json\") == 0) {\n",
    "            if (json) return 3;\n",
    "            json = 1;\n",
    "        } else if (strcmp(a, \"--seed\") == 0) {\n",
    "            if (i + 1 >= argc || seed_cnt >= 64u || argv[i + 1][0] == '-' || s0_path_has_bad_chars(argv[i + 1])) return 3;\n",
    "            seeds[seed_cnt++] = argv[++i];\n",
    "        } else if (strcmp(a, \"--max-tokens\") == 0) {\n",
    "            if (mt_set || i + 1 >= argc || !s0_parse_strict_u64(argv[i + 1], &max_tokens)) return 3;\n",
    "            ++i; mt_set = 1;\n",
    "        } else if (a[0] == '-') {\n",
    "            return 3;\n",
    "        } else {\n",
    "            if (in_cnt >= 64u || s0_path_has_bad_chars(a)) return 3;\n",
    "            inputs[in_cnt++] = a;\n",
    "        }\n",
    "    }\n",
    "    if (in_cnt == 0u) return 3;\n",
    "    if (!s0_rm_set_root(inputs[0], root)) return 3;\n",
    "    for (i = 0; (size_t)i < in_cnt; ++i) {\n",
    "        const char *p = inputs[i];\n",
    "        if (s0_check_path_nofollow(p, 1)) {\n",
    "            if (s0_rm_walk_dir(p, 0u, &visited, &st) != 0) { rc = 3; goto cleanup; }\n",
    "        } else if (s0_check_path_nofollow(p, 0)) {\n",
    "            if (s0_ends_with_sn_toml(p)) {\n",
    "                char pd[S0_MAX_PATH]; s0_parent_dir(p, pd, sizeof(pd));\n",
    "                if (!s0_check_path_nofollow(pd, 1) || s0_rm_walk_dir(pd, 0u, &visited, &st) != 0) { rc = 3; goto cleanup; }\n",
    "            } else if (!s0_rm_push_str(&st.files, &st.file_cnt, &st.file_cap, p)) { rc = 3; goto cleanup; }\n",
    "        } else { rc = 3; goto cleanup; }\n",
    "    }\n",
    "    if (!s0_rm_dedup(root, &st)) { rc = 3; goto cleanup; }\n",
    "    for (i = 0; (size_t)i < seed_cnt; ++i) {\n",
    "        char *buf = (char *)malloc(S0_MAX_PATH);\n",
    "        if (!buf) { rc = 3; goto cleanup; }\n",
    "        s0_rm_rel_path(root, seeds[i], buf, S0_MAX_PATH);\n",
    "        seed_rels[seed_rel_cnt++] = buf;\n",
    "    }\n",
    "    for (i = 0; (size_t)i < st.file_cnt; ++i) {\n",
    "        char rel[S0_MAX_PATH]; char *src = NULL; size_t slen = 0u, k = 0u, fn_idx = 0u;\n",
    "        S0WMod mod;\n",
    "        S0RmStatus status;\n",
    "        memset(&mod, 0, sizeof(mod));\n",
    "        s0_rm_rel_path(root, st.files[i], rel, sizeof(rel));\n",
    "        status = S0_RM_UNPARSED;\n",
    "        if (s0_fx_read_file(st.files[i], &src, &slen) == 0) {\n",
    "            ast = calloc(1u, sizeof(*ast));\n",
    "            status = ast ? s0_rm_check_file(src, slen, ast) : S0_RM_OOM;\n",
    "        }\n",
    "        if (status != S0_RM_CHECKED) {\n",
    "            if (status == S0_RM_OOM || !s0_rm_push_str(&st.degraded, &st.deg_cnt, &st.deg_cap, rel)) {\n",
    "                free(src); rc = 3; goto cleanup;\n",
    "            }\n",
    "            if (status == S0_RM_UNPARSED) { free(src); free(ast); ast = NULL; continue; }\n",
    "        }\n",
    "        mod.items = (S0WItem *)calloc(S0_W_MAX_ITEMS, sizeof(S0WItem));\n",
    "        mod.impls = (S0WImpl *)calloc(S0_W_MAX_IMPLS, sizeof(S0WImpl));\n",
    "        if (!mod.items || !mod.impls) { free(mod.items); free(mod.impls); free(src); rc = 3; goto cleanup; }\n",
    "        s0_w_scan_module(src, slen, &mod);\n",
    "        for (k = 0u; k < mod.item_cnt && st.sym_cnt < S0_RM_MAX_SYMS; ++k) {\n",
    "            const S0WItem *it = &mod.items[k];\n",
    "            S0RmSym *sym = NULL;\n",
    "            if (it->kind != S0_WK_FN) continue;\n",
    "            if (st.sym_cnt >= st.sym_cap) {\n",
    "                size_t nc = st.sym_cap ? st.sym_cap * 2u : 32u;\n",
    "                S0RmSym *ns = (S0RmSym *)realloc(st.syms, nc * sizeof(S0RmSym));\n",
    "                if (!ns) { free(mod.items); free(mod.impls); free(src); rc = 3; goto cleanup; }\n",
    "                st.syms = ns; st.sym_cap = nc;\n",
    "            }\n",
    "            sym = &st.syms[st.sym_cnt++]; memset(sym, 0, sizeof(*sym));\n",
    "            s0_copy_str(sym->file, sizeof(sym->file), rel);\n",
    "            sym->fn_index = fn_idx;\n",
    "            { S0StrBuf hb; hb.data = sym->handle; hb.len = 0u; hb.cap = sizeof(sym->handle); sym->handle[0] = '\\0'; (void)s0_sb_puts(&hb, \"@fn:\"); (void)s0_sb_put_u32(&hb, (uint32_t)fn_idx); }\n",
    "            ++fn_idx;\n",
    "            s0_copy_str(sym->name, sizeof(sym->name), it->name);\n",
    "            sym->is_pub = it->is_pub;\n",
    "            if (!s0_rm_format_sig(src, it, &sym->sig)) { free(mod.items); free(mod.impls); free(src); rc = 3; goto cleanup; }\n",
    "            s0_rm_collect_callees(src, it, sym);\n",
    "        }\n",
    "        if (json && fn_idx && status == S0_RM_CHECKED) s0_rm_dep_hashes(src, slen, ast, st.syms + st.sym_cnt - fn_idx, fn_idx);\n",
    "        free(ast); ast = NULL;\n",
    "        free(mod.items); free(mod.impls); free(src);\n",
    "    }\n",
    "    s0_rm_compute_ranks(&st, seed_rels, seed_rel_cnt);\n",
    "    if (st.sym_cnt > 1u) qsort(st.syms, st.sym_cnt, sizeof(S0RmSym), s0_rm_cmp_sym);\n",
    "    {\n",
    "        size_t best = st.sym_cnt;\n",
    "        if (max_tokens > 0u && st.sym_cnt > 0u) {\n",
    "            size_t lo = 0u, hi = st.sym_cnt;\n",
    "            best = 0u;\n",
    "            while (lo <= hi) {\n",
    "                size_t mid = lo + (hi - lo) / 2u;\n",
    "                int ok = json ? s0_rm_render_json(&st, mid, st.sym_cnt - mid, max_tokens, &out)\n",
    "                              : s0_rm_render_text(&st, mid, st.sym_cnt - mid, &out);\n",
    "                if (!ok) { rc = 3; goto cleanup; }\n",
    "                if ((uint64_t)s0_estimate_tokens((const unsigned char *)out.data, out.len) <= max_tokens) {\n",
    "                    best = mid; lo = mid + 1u;\n",
    "                } else if (mid == 0u) { s0_fx_buf_free(&out); break; }\n",
    "                else hi = mid - 1u;\n",
    "                s0_fx_buf_free(&out);\n",
    "            }\n",
    "        }\n",
    "        if (!(json ? s0_rm_render_json(&st, best, st.sym_cnt - best, max_tokens, &out)\n",
    "                   : s0_rm_render_text(&st, best, st.sym_cnt - best, &out))) { rc = 3; goto cleanup; }\n",
    "        fwrite(out.data, 1u, out.len, stdout); fflush(stdout);\n",
    "    }\n",
    "cleanup:\n",
    "    free(ast);\n",
    "    s0_fx_buf_free(&out);\n",
    "    for (i = 0; (size_t)i < seed_rel_cnt; ++i) free(seed_rels[i]);\n",
    "    s0_rm_free_state(&st);\n",
    "    return rc;\n",
    "}\n",
    "\n",
);

pub(crate) fn smoke_test_native_repomap(repo_root: &Path, bin_path: &Path) -> Result<(), String> {
    let rules = repo_root.join("wave1/lint/rules.sn");
    let rules_s = rules.to_string_lossy().into_owned();
    let txt = Command::new(bin_path)
        .args(["repo-map", &rules_s])
        .output()
        .map_err(|e| format!("Failed spawning repo-map text: {e}"))?;
    let txt_s = String::from_utf8_lossy(&txt.stdout);
    if txt.status.code() != Some(0) || !txt_s.contains("# shulni repo-map (files=1 symbols=") {
        return Err(format!(
            "repo-map text unexpected ({:?}): {txt_s}",
            txt.status.code()
        ));
    }
    let jsn = Command::new(bin_path)
        .args(["repo-map", "--json", &rules_s])
        .output()
        .map_err(|e| format!("Failed spawning repo-map --json: {e}"))?;
    let jsn_s = String::from_utf8_lossy(&jsn.stdout);
    for needle in [
        "\"schema_version\":1",
        "\"files_scanned\":1",
        "\"dep_env_hash\":",
        "\"symbols\":[",
    ] {
        if jsn.status.code() != Some(0) || !jsn_s.contains(needle) {
            return Err(format!("repo-map --json missing {needle}: {jsn_s}"));
        }
    }
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!(
        "sn-xtask-native-repomap-smoke-{}-{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    crate::ensure_safe_dir_nofollow(&tmp)?;
    let res = (|| -> Result<(), String> {
        let a_sn = tmp.join("a.sn");
        let b_sn = tmp.join("b.sn");
        crate::write_atomic_nofollow(&a_sn, b"pub fn alpha(x: U32) -> U32 ! {} { beta(x) }\n")?;
        crate::write_atomic_nofollow(&b_sn, b"pub fn beta(x: U32) -> U32 ! {} { x }\n")?;
        let tmp_s = tmp.to_string_lossy().into_owned();
        let a_s = a_sn.to_string_lossy().into_owned();
        let seeded = Command::new(bin_path)
            .args([
                "repo-map",
                "--json",
                "--seed",
                &a_s,
                "--max-tokens",
                "0",
                &tmp_s,
            ])
            .output()
            .map_err(|e| format!("Failed spawning repo-map --seed: {e}"))?;
        let ss = String::from_utf8_lossy(&seeded.stdout);
        if seeded.status.code() != Some(0)
            || !ss.contains("\"files_scanned\":2")
            || !ss.contains("\"total_symbols\":2")
        {
            return Err(format!("repo-map --seed unexpected: {ss}"));
        }
        let capped = Command::new(bin_path)
            .args(["repo-map", "--json", "--max-tokens", "45", &tmp_s])
            .output()
            .map_err(|e| format!("Failed spawning repo-map capped: {e}"))?;
        let cs = String::from_utf8_lossy(&capped.stdout);
        if capped.status.code() != Some(0) || !cs.contains("\"omitted_symbols\":") {
            return Err(format!("repo-map capped unexpected: {cs}"));
        }
        let bad = Command::new(bin_path)
            .args(["repo-map", "--max-tokens", "01", &tmp_s])
            .output()
            .map_err(|e| format!("Failed spawning repo-map bad tokens: {e}"))?;
        if bad.status.code() != Some(3) {
            return Err(format!(
                "repo-map bad max-tokens exited {:?}, expected 3",
                bad.status.code()
            ));
        }
        let seed_flag = Command::new(bin_path)
            .args(["repo-map", "--seed", "--json", &tmp_s])
            .output()
            .map_err(|e| format!("Failed spawning repo-map --seed --json: {e}"))?;
        if seed_flag.status.code() != Some(3) {
            return Err(format!(
                "repo-map --seed --json exited {:?}, expected 3",
                seed_flag.status.code()
            ));
        }
        // Path aliases must share one ranking identity, including seed paths.
        let samples = tmp.join("samples");
        crate::ensure_safe_dir_nofollow(&samples)?;
        let core = samples.join("core.sn");
        let nine =
            "pub fn nine(a: U8, b: U8, c: U8, d: U8, e: U8, f: U8, g: U8, h: U8, i: U8) -> U8 ! {}";
        crate::write_atomic_nofollow(&core, format!("{nine} {{ i }}\n").as_bytes())?;
        let map_bin = std::path::absolute(bin_path).map_err(|e| e.to_string())?;
        let map = |args: &[&str]| -> Result<String, String> {
            let result = Command::new(&map_bin)
                .current_dir(&tmp)
                .arg("repo-map")
                .args(args)
                .output()
                .map_err(|e| format!("Failed spawning repo-map with aliases: {e}"))?;
            if !result.status.success() {
                return Err(format!("repo-map {args:?} failed: {:?}", result.status));
            }
            Ok(String::from_utf8_lossy(&result.stdout).into_owned())
        };
        let single = map(&["--json", "samples/core.sn"])?;
        let aliases = map(&[
            "--json",
            "samples/core.sn",
            "./samples/core.sn",
            "samples/./core.sn",
            &core.to_string_lossy(),
        ])?;
        if single != aliases || !single.contains(nine) || !map(&["samples"])?.contains(nine) {
            return Err(format!("repo-map signature or alias mismatch: {aliases}"));
        }
        crate::write_atomic_nofollow(
            &samples.join("other.sn"),
            b"pub fn other() -> U8 ! {} { 1 }\n",
        )?;
        if map(&[
            "--json",
            "--seed",
            "./samples/other.sn",
            "samples",
            "./samples/core.sn",
        ])? != map(&["--json", "--seed", "samples/other.sn", "./samples"])?
        {
            return Err("repo-map seed rank changed with path aliases".to_owned());
        }
        let params = (0..12)
            .map(|i| format!("an_extended_name_that_uses_more_than_forty_bytes_{i}: U8"))
            .collect::<Vec<_>>()
            .join(", ");
        let long = format!("pub fn many({params}) -> U8 ! {{}}");
        crate::write_atomic_nofollow(&core, format!("{long} {{ 0 }}\n").as_bytes())?;
        if !map(&["--json", "samples/core.sn"])?.contains(&long) {
            return Err("repo-map truncated a signature longer than 512 bytes".to_owned());
        }
        fs::remove_dir_all(&samples).map_err(|e| e.to_string())?;
        // Compare Rust repo-map vectors by symbol, independently of ranking.
        let check_hashes = |source: &str, expected: &[(&str, &str)]| -> Result<(), String> {
            crate::write_atomic_nofollow(&a_sn, source.as_bytes())?;
            let output = Command::new(bin_path)
                .args(["repo-map", "--json", &a_s])
                .output()
                .map_err(|e| format!("Could not run repo-map: {e}"))?;
            let json = String::from_utf8_lossy(&output.stdout);
            for (name, hash) in expected {
                let matches = json.split("},{").any(|symbol| {
                    symbol.contains(&format!("\"name\":\"{name}\""))
                        && symbol.contains(&format!("\"dep_env_hash\":\"{hash}\""))
                });
                if !output.status.success() || !matches {
                    return Err(format!(
                        "Expected {name} dependency hash {hash} for {source}: {json}"
                    ));
                }
            }
            Ok(())
        };
        // Body changes leave callers stable. Contracts invalidate indirect callers.
        for (body, entry, outer) in [
            ("{ x + 1 }", "067d48166bfb", "64c835177142"),
            ("{ x + 2 }", "067d48166bfb", "64c835177142"),
            ("requires x < 20 { x + 1 }", "fed27d0a66ca", "87dd3ed16c46"),
        ] {
            let source = format!(
                "pub fn outer(y: U64) -> U64 ! {{}} {{ entry(y) }}\n\
                 pub fn entry(x: U64) -> U64 ! {{}} {{ helper(x) }}\n\
                 pub fn helper(x: U64) -> U64 ! {{}} {body}\n"
            );
            check_hashes(
                &source,
                &[
                    ("helper", "e3b0c44298fc"),
                    ("entry", entry),
                    ("outer", outer),
                ],
            )?;
        }
        check_hashes(
            "fn def(x: U32) -> U32 ! {} { abc(x) }\nfn abc(x: U32) -> U32 ! {} { def(x) }\n",
            &[("abc", "6e9797ad9f64"), ("def", "6e9797ad9f64")],
        )?;
        check_hashes(
            "extern fn read(x: U32) -> U32 ! {Io}\nfn f(x: U32) -> U32 ! {Io} { read(x) }\n",
            &[("f", "eb276b4544b7")],
        )?;
        for (fields, leaf, f) in [
            ("x: U32", "b426587a032e", "c1ed8989349d"),
            ("x: U32, y: U32", "45d205abaa47", "0539a5b090fa"),
        ] {
            let source = format!(
                "struct Foo {{ {fields} }}\npub fn leaf(x: Foo) -> U32 ! {{}} {{ x.x }}\n\
                 fn f(x: Foo) -> U32 ! {{}} {{ leaf(x) + leaf(x) }}\n"
            );
            check_hashes(&source, &[("leaf", leaf), ("f", f)])?;
        }
        check_hashes("fn f(x: U32) -> U32 ! {} { missing(x) }\n", &[("f", "")])?;
        // A semantic error keeps f visible without a dependency hash. Syntax
        // and lexical errors discard the whole file, including valid prefixes.
        crate::write_atomic_nofollow(&tmp.join("broken.sn"), b"pub fn bad( -> U64 {\n")?;
        crate::write_atomic_nofollow(
            &tmp.join("lex.sn"),
            b"pub fn prefix() -> U32 ! {} { 0 }\n$\n",
        )?;
        crate::write_atomic_nofollow(&tmp.join("empty.sn"), b"// No functions.\n")?;
        for json in [false, true] {
            let mut command = Command::new(bin_path);
            command.arg("repo-map");
            if json {
                command.arg("--json");
            }
            let result = command
                .arg(&tmp_s)
                .output()
                .map_err(|e| format!("Could not run degraded repo-map: {e}"))?;
            let output = String::from_utf8_lossy(&result.stdout);
            let summary = if json {
                r#""files_scanned":5,"degraded_files":["a.sn","broken.sn","lex.sn"]"#
            } else {
                "# shulni repo-map (files=5 symbols=2/2)"
            };
            if !result.status.success()
                || !output.contains(summary)
                || !output.contains("fn f(")
                || !output.contains("fn beta(")
                || output.contains("fn bad(")
                || output.contains("fn prefix(")
                || (json && !output.contains(r#""total_symbols":2"#))
            {
                return Err(format!("Unexpected degraded repo-map: {output}"));
            }
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let real_dir = tmp.join("real_dir");
            let sym_dir = tmp.join("sym_dir");
            crate::ensure_safe_dir_nofollow(&real_dir)?;
            let target_sn = real_dir.join("a.sn");
            crate::write_atomic_nofollow(&target_sn, b"pub fn alpha() -> U32 ! {} { 1 }\n")?;
            symlink(&real_dir, &sym_dir).map_err(|e| e.to_string())?;
            for p in [
                sym_dir.to_string_lossy().into_owned(),
                sym_dir.join("a.sn").to_string_lossy().into_owned(),
            ] {
                let res = Command::new(bin_path)
                    .args(["repo-map", &p])
                    .output()
                    .map_err(|e| format!("Failed spawning repo-map symlink probe: {e}"))?;
                if res.status.code() != Some(3) {
                    return Err(format!(
                        "repo-map exited {:?}, expected 3 on symlink path {p}",
                        res.status.code()
                    ));
                }
            }
        }
        Ok(())
    })();
    let _ = fs::remove_dir_all(&tmp);
    res
}

#[cfg(test)]
mod tests {
    use super::REPOMAP_C_SRC;

    #[test]
    fn repomap_c_source_covers_pagerank_and_stays_safe() {
        for needle in [
            "s0_cmd_repo_map",
            "s0_rm_compute_ranks",
            "S0_RM_RANK_SCALE",
            "s0_estimate_tokens",
            "s0_check_path_nofollow",
            "_findfirst",
        ] {
            assert!(REPOMAP_C_SRC.contains(needle), "missing {needle}");
        }
        assert!(!REPOMAP_C_SRC.contains("FindFirstFileA"));
        assert!(!REPOMAP_C_SRC.contains("strncpy"));
        assert!(!REPOMAP_C_SRC.contains("realpath"));
        assert!(!REPOMAP_C_SRC.contains("snprintf("));
        assert!(!REPOMAP_C_SRC.contains("__uint128_t"));
    }
}
