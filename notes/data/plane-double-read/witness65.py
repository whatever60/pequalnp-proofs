"""The 65-gate witness for OpenGoat L-meta-2082. Run with Python 3.

Write H_p for the OR of the four lines through p, and A for the OR of the
twelve rows x_p AND H_p with p different from 2. The output is

    (A OR x_2) AND (A OR H_2) = A OR (x_2 AND H_2).

The twelve rows and their union cost 48 + 11 gates. H_2 costs 3 and
the displayed output costs 3, for a total of 65. Both operands share A.
On an incident pair (p,l) with l missing point 2, x_2 and H_2 are
both false. Each accepting proof of the final AND must therefore unfold
A twice. Each copy contains both leaves x_p and y_l. This applies to
9 lines times 4 points and includes (0,0).

On a line through 2, if p differs from 2, the first factor can pick A
and the second can pick H_2, reading the point only once. If p is 2,
the two factors can pick x_2 and H_2. Thus the set of 36 is exact.
"""

from itertools import combinations


ORDER = 13
DISPLACEMENTS = (0, 1, 3, 9)
EXCEPTIONAL = 2


def neighbors(point):
    return tuple((point - d) % ORDER for d in DISPLACEMENTS)


def circuit():
    gates = []

    def add(op, left, right):
        out = 2 * ORDER + len(gates)
        assert 0 <= left < out and 0 <= right < out and left != right
        gates.append((op, left, right))
        return out

    def pencil(p):
        a, b, c, d = (ORDER + l for l in neighbors(p))
        return add('or', add('or', a, b), add('or', c, d))

    rows = [add('and', p, pencil(p)) for p in range(ORDER) if p != EXCEPTIONAL]
    rest = rows[0]
    for term in rows[1:]:
        rest = add('or', rest, term)
    exceptional_lines = pencil(EXCEPTIONAL)
    left = add('or', rest, EXCEPTIONAL)
    right = add('or', rest, exceptional_lines)
    return gates, add('and', left, right)


def evaluate(gates, input_mask, single_leaf=None):
    """Value and the optional exactly-one-leaf coefficient from the desk statement.

    With a distinguished leaf the value is evaluated with that input switched off.
    """
    width = 2 * ORDER
    values = [bool(input_mask & (1 << i)) and i != single_leaf for i in range(width)]
    singles = [i == single_leaf and bool(input_mask & (1 << i)) for i in range(width)]
    for op, a, b in gates:
        if op == 'and':
            singles.append((values[a] and singles[b]) or (singles[a] and values[b]))
            values.append(values[a] and values[b])
        else:
            singles.append(singles[a] or singles[b])
            values.append(values[a] or values[b])
    return values, singles


def verify():
    gates, output = circuit()
    assert len(gates) == 65 and output == 90
    assert all(len(set(neighbors(p)) & set(neighbors(r))) == 1
               for p, r in combinations(range(ORDER), 2))
    double = set()
    for p in range(ORDER):
        for l in neighbors(p):
            point, line = p, ORDER + l
            pair = (1 << point) | (1 << line)
            assert evaluate(gates, pair)[0][output]
            if not any(evaluate(gates, pair, v)[1][output] for v in (point, line)):
                double.add((p, l))
    expected = {(p, l) for p in range(ORDER) for l in neighbors(p)
                if l not in neighbors(EXCEPTIONAL)}
    assert double == expected and (0, 0) in double and len(double) == 36

    # Every independent input lies below one of these. Together with the
    # 52 minimal positives, they characterize the function by monotonicity.
    all_lines = (1 << ORDER) - 1
    pencils = [sum(1 << l for l in neighbors(p)) for p in range(ORDER)]
    for points in range(1 << ORDER):
        lines = all_lines
        for p, hood in enumerate(pencils):
            if points & (1 << p):
                lines &= ~hood
        assert not evaluate(gates, points | (lines << ORDER))[0][output]
    print('65 gates, distinct earlier operands, 52 incident pairs and 8192 negative tests passed.')
    print('Exactly 36 double-read pairs, including (0, 0).')


if __name__ == '__main__':
    verify()
