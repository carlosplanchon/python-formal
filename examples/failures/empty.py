def fits(start: int, length: int, end: int) -> bool:
    """
    requires 0 <= start <= end
    requires length >= 0
    requires length < 0
    ensures result == (start + length <= end)
    """
    return length <= end - start
