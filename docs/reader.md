# A reader that must make progress

A reader has already collected four bytes. The next chunk contains zero bytes. The sender says more will follow. Should the reader keep the four bytes or reject the response?

[reader.py](../examples/reader.py) models a single decision inspired by FirmaUY's `transmit_collect`. It takes the previous count, the size of one additional chunk, a byte limit and a flag that indicates whether more data will follow. It returns the new count or `-1` to reject the response.

The example is independent of FirmaUY. It needs no card, hardware drivers, network access or external data.

## The contract

```python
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
    if total > limit:
        return -1
    if more and size == 0:
        return -1
    return total
```

| Received | Size | Limit | More | Required result | Reason |
| ---: | ---: | ---: | --- | ---: | --- |
| 4 | 0 | 4096 | `True` | -1 | A continuation must make progress. |
| 4 | 0 | 4096 | `False` | 4 | An empty final chunk is allowed. |
| 4095 | 1 | 4096 | `False` | 4096 | Reaching the limit is allowed. |
| 4095 | 2 | 4096 | `False` | -1 | The new count exceeds the limit. |

## Three ways to get it wrong

Run each command separately from the project root. Each failure example should exit with code 1. Z3 may find a different witness from the one shown here.

### Leave a decision open

```sh
python pf.py examples/failures/ambiguous.py
```

The [weaker version](../examples/failures/ambiguous.py) omits the last promise and the corresponding guard. At `(4, 0, 4096, True)` the rules permit both `-1` and `4`. Deleting only that promise from the correct implementation also yields `AMBIGUOUS`.

### Keep the contract and forget the guard

```sh
python pf.py examples/failures/no_progress.py
```

The [implementation](../examples/failures/no_progress.py) returns `4` for that same input. The full contract requires `-1`. This is a `VIOLATION`.

### Reject the last valid byte

```sh
python pf.py examples/failures/limit.py
```

The [boundary error](../examples/failures/limit.py) changes `>` to `>=`. A chunk that ends exactly at the limit is legal, so rejecting it is a `VIOLATION`.

## What the proof covers

```sh
python pf.py examples/reader.py
lean proofs/Reader.lean
```

The [generated proof](../proofs/Reader.lean) establishes exactly one result for each permitted set of inputs. It covers one additional chunk. The initial response, the surrounding loop, transport errors, termination of the whole protocol and the behavior of any physical device remain outside the model.

[Back to Python Formal](../README.md)
