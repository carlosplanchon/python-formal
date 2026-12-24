def give(stock: int, order: int) -> int:
    """
    requires stock >= 0 and order >= 0
    ensures 0 <= result <= stock
    ensures result <= order
    ensures result == order or result == stock
    """
    return order if order <= stock else stock
