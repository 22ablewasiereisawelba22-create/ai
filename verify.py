"""Verify the finite inequalities and the 31-edge example in the note.

Run with Python 3. Only the standard library is required. All comparisons
use exact rational arithmetic and remain active under `python -O`.
"""

from fractions import Fraction


# A coefficient tuple represents p_0 + p_1*z + p_2*z^2 + p_3*z^3.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
Z = (0, 1, 0, 0)
Z2 = (0, 0, 1, 0)
Z3 = (0, 0, 0, 1)
Z_INVERSE = (0, -1, 0, 1)
LOWER = Fraction(12720196495140, 10**13)
UPPER = Fraction(12720196495142, 10**13)
Q = Fraction(101, 102)
TAU = Fraction(1001, 1000)
MARGIN = Fraction(1, 8000)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def scale(poly, factor):
    return tuple(factor * coefficient for coefficient in poly)


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def evaluate_row(row, vector):
    value = ZERO
    for poly, coordinate in zip(row, vector):
        value = add(value, scale(poly, coordinate))
    return value


def divide_by_z(poly):
    # z^-1 = z^3 - z because z^4 = z^2 + 1.
    p0, p1, p2, p3 = poly
    return (p1, p2 - p0, p3, p0)


def lower_bound(poly):
    value = Fraction(0)
    for exponent, coefficient in enumerate(poly):
        endpoint = LOWER if coefficient >= 0 else UPPER
        value += coefficient * endpoint**exponent
    return value


def root_polynomial(x):
    return x**4 - x**2 - 1


def verify_cone():
    require(1 < LOWER < UPPER, "invalid root interval")
    require(root_polynomial(LOWER) < 0 < root_polynomial(UPPER), "root is not bracketed")
    require(Q * TAU**4 < 1, "q times tau^4 must be below 1")
    require(Fraction(7, 6) * TAU < LOWER, "large-arity bound failed")

    a = Fraction(101, 100)
    c = Fraction(102, 100)
    rows = (
        (scale(Z3, a), ZERO, ZERO, ZERO, ZERO),
        (Z2, ONE, ZERO, ZERO, ZERO),
        (scale(ONE, c),) * 3 + (ZERO,) * 2,
        (scale(Z, a), scale(Z_INVERSE, a), scale(Z_INVERSE, a), ZERO, ZERO),
        (scale(Z_INVERSE, c),) * 4 + (ZERO,),
    )
    mixed = tuple(
        add(scale(left, Fraction(1, 10)), scale(right, Fraction(9, 10)))
        for left, right in zip(rows[0], rows[1])
    )
    support_rows = rows + (mixed,)
    # For arities 1 through 6, each entry selects the row used to bound
    # the corresponding transformed row. Indices 0 through 5 mean ABCDEM.
    choices = (
        (0, 0, 5, 5, 1),
        (1, 1, 1, 1, 1),
        (2, 3, 1, 2, 1),
        (4, 2, 1, 1, 1),
        (4, 2, 1, 1, 0),
        (2, 1, 0, 1, 0),
    )
    for row in rows:
        difference = add(rows[0][0], scale(row[0], -1))
        require(difference == ZERO or lower_bound(difference) > 0, "initial row bound failed")

    zeros = positives = 0
    for arity, support_indices in enumerate(choices, 1):
        for target_index, support_index in enumerate(support_indices):
            for height in range(1, 6):
                ray = (1,) * height + (0,) * (5 - height)
                # At arity 6 the last stored coordinate is counted twice.
                head = sum(ray[:arity]) + (ray[4] if arity == 6 else 0)
                transformed = (head,) + ray[:4]
                value = evaluate_row(rows[target_index], transformed)
                for _ in range(arity):
                    value = divide_by_z(value)
                if arity != 2:
                    value = scale(value, 1 / Q)
                support = evaluate_row(support_rows[support_index], ray)
                difference = add(support, scale(value, -1))
                if difference == ZERO:
                    zeros += 1
                else:
                    require(
                        lower_bound(difference) > MARGIN,
                        f"prefix check failed at arity {arity}, row {target_index}, height {height}",
                    )
                    positives += 1
    require((zeros, positives) == (17, 133), "unexpected prefix check totals")
    print(f"Cone certificate: {zeros + positives} checks, {zeros} exact zeros, "
          f"{positives} positive margins greater than {MARGIN}.")


def verify_example():
    counts = [1]
    edges = 0
    for vertex in range(1, 17):
        if vertex == 1:
            parents = (0,)
        elif vertex in {3, 7, 14, 16}:
            parents = (vertex - 1, vertex - 3)
        else:
            parents = (vertex - 1, vertex - 2)
        require(len(set(parents)) == len(parents), "parallel edges in example")
        require(all(0 <= parent < vertex for parent in parents), "invalid edge in example")
        counts.append(sum(counts[parent] for parent in parents))
        edges += len(parents)
    require((edges, counts[-1]) == (31, 1143), "example has incorrect edge or path count")
    print(f"Example: {len(counts)} vertices, {edges} edges, {counts[-1]} paths.")


if __name__ == "__main__":
    verify_cone()
    verify_example()
