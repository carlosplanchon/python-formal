def accumulate(received: int, size: int, limit: int, more: bool) -> int:
    """
    requires 0 <= received <= limit
    requires size >= 0
    ensures result == -1 or result == received + size
    ensures received + size > limit => result == -1
    ensures received + size <= limit and (size > 0 or not more) => result == received + size
    ensures size == 0 and more => result == -1
    """
    total = received + size
    if total >= limit:
        return -1
    if more and size == 0:
        return -1
    return total
