from blocks import *
from pblock import complete

J = norm(
    [(i, i + r * 5) for i in range(5) for r in (1, 2, 3)]
    + [(5 + i, 5 + (i + 1) % 5) for i in range(5)]
    + [(10 + i, 10 + (i + 1) % 10) for i in range(10)]
)
if __name__ == "__main__":
    assert critical(J) and girth(J)
    audit("J", candidates(J))
