"""Check the genus-five matching witnesses over F_101. Requires SymPy."""

import sympy as sp

PRIME = 101
T, z = sp.symbols("T z")


def inverse(value):
    return pow(int(value) % PRIME, -1, PRIME)


def matrix_inverse(matrix):
    # All matrices here have determinant one.
    return matrix.adjugate()


def matrix_mod(matrix):
    return matrix.applyfunc(lambda x: int(x) % PRIME)


def knot_witness(n, eigenvalue, riley_coordinate):
    """Petersen's meridian, relator and longitude for J(4,2n)."""
    reciprocal = inverse(eigenvalue)
    a = sp.Matrix([[eigenvalue, 1], [0, reciprocal]])
    b = sp.Matrix([[eigenvalue, 0], [z, reciprocal]])
    ai, bi = matrix_inverse(a), matrix_inverse(b)
    word = [a, bi, a, bi, ai, b, ai, b]
    w = sp.eye(2)
    reversed_word = sp.eye(2)
    for letter, reversed_letter in zip(word, reversed(word)):
        w *= letter
        reversed_word *= reversed_letter

    if n < 0:
        w = matrix_inverse(w)
        reversed_word = matrix_inverse(reversed_word)

    powered_word = w**abs(n)
    riley = sp.Poly(
        (eigenvalue - reciprocal) * powered_word[0, 1] + powered_word[1, 1],
        z, modulus=PRIME,
    )
    assert riley.eval(riley_coordinate) == 0
    derivative = int(riley.diff().eval(riley_coordinate)) % PRIME
    assert derivative
    assert riley_coordinate % PRIME
    assert (riley_coordinate + (eigenvalue - reciprocal)**2) % PRIME

    a = matrix_mod(a)
    b = matrix_mod(b.subs(z, riley_coordinate))
    powered_word = matrix_mod(powered_word.subs(z, riley_coordinate))
    assert matrix_mod(a * powered_word) == matrix_mod(powered_word * b)
    longitude = matrix_mod(
        powered_word * matrix_mod(reversed_word.subs(z, riley_coordinate))**abs(n)
    )
    assert matrix_mod(a * longitude) == matrix_mod(longitude * a)
    trace = int(a.trace()) % PRIME
    longitude_trace = int(longitude.trace()) % PRIME
    h = (longitude_trace**2 - 4) * inverse(trace**2 - 4) % PRIME
    assert trace and h
    return h, longitude_trace, derivative


def conic_inverse(eigenvalue):
    reciprocal = inverse(eigenvalue)
    determinant_inverse = inverse(eigenvalue - reciprocal)
    return tuple(
        value * determinant_inverse % PRIME
        for value in (-reciprocal, eigenvalue, -1, 1)
    )


def quartic_invariants(q, second_q, h, second_h):
    """Apply OpenAI's equations (3.6)-(3.7) and Proposition 3.2."""
    c = (q + inverse(q)) % PRIME
    second_c = (second_q + inverse(second_q)) % PRIME
    x_center = 2 * inverse(h * (4 - c**2)) % PRIME
    y_center = c * x_center * inverse(2) % PRIME
    b = (
        (x_center - 2) * inverse(h)
        - (x_center**2 + y_center**2 + c**2 - c * x_center * y_center - 4)
    ) % PRIME
    assert b

    alpha, beta, gamma, epsilon = conic_inverse(q)
    x = x_center + alpha * T + (beta * b % PRIME) / T
    y = y_center + gamma * T + (epsilon * b % PRIME) / T
    A = x**2 - 4
    B = (y - 2) * inverse(second_h) - second_c**2 + 4
    assert not sp.Poly(sp.expand(T * B), T, modulus=PRIME).is_zero

    alpha, beta, gamma, epsilon = conic_inverse(second_q)
    a4 = alpha**2 * A
    a3 = 4 * gamma
    a2 = 2 * alpha * beta * A * B - 4 * A - 8
    a1 = 4 * epsilon * B
    a0 = beta**2 * A * B**2
    I = 12 * a4 * a0 - 3 * a3 * a1 + a2**2
    J = (
        72 * a4 * a2 * a0 + 9 * a3 * a2 * a1 - 27 * a4 * a1**2
        - 27 * a0 * a3**2 - 2 * a2**3
    )
    i = sp.Poly(sp.expand(T**6 * I), T, modulus=PRIME)
    j = sp.Poly(sp.expand(T**9 * J), T, modulus=PRIME)
    assert i.degree() == 12
    assert j.degree() == 18
    assert sp.gcd(i, j).degree() == 0
    return i, j


def main():
    witnesses = [
        (6, 4, 23, (22, 15, 16), (47, 92, 20, 65)),
        (-6, 5, 67, (33, 96, 77), (79, 38, 79, 38)),
    ]
    for n, eigenvalue, riley_coordinate, expected_knot, expected_quartic in witnesses:
        result = knot_witness(n, eigenvalue, riley_coordinate)
        assert result == expected_knot
        h, _, derivative = result
        i, j = quartic_invariants(eigenvalue, eigenvalue, h, h)
        coefficients = tuple(int(v) % PRIME for v in (i.LC(), j.LC(), i.TC(), j.TC()))
        assert coefficients == expected_quartic
        print(
            f"n={n}: q={eigenvalue}, Riley coordinate={riley_coordinate}, h={h}, "
            f"relator derivative={derivative}; invariant degrees=(12,18), gcd=1"
        )


if __name__ == "__main__":
    main()
