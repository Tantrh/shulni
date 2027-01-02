/// Returns `true` when placing `disk` onto `dest_top` satisfies Tower of Hanoi rules.
/// Rejects `disk == 0` and any drop where `disk >= top`.
pub fn is_legal_drop(disk: u8, dest_top: Option<u8>) -> bool {
    disk > 0 && dest_top.is_none_or(|t| disk < t)
}

#[cfg(test)]
mod tests {
    use super::is_legal_drop;

    #[test]
    fn validates_hanoi_disk_drop_ordering_fail_closed() {
        assert!(!is_legal_drop(0, None));
        assert!(is_legal_drop(1, None));
        assert!(is_legal_drop(1, Some(2)));
        assert!(!is_legal_drop(2, Some(2)));
        assert!(!is_legal_drop(3, Some(2)));
    }
}

fn main() {}
