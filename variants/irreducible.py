"""A second length-factor certificate, independent of check_family.py."""
from itertools import product


def primitive_irreducible(coefficients, prime):
    # The constant is one. A proper rational factorization would survive
    # reduction modulo any prime preserving the degree.
    if coefficients[0] != 1 or not coefficients[-1] % prime:
        raise ValueError("Missing normalization or a degree drop")
    tested = 0
    for degree in range(1, (len(coefficients)-1)//2+1):
        for tail in product(range(prime), repeat=degree):
            # Divide by the monic polynomial with the given lower coefficients.
            r = [v % prime for v in coefficients]
            while len(r) > degree:
                leading = r.pop()
                for j, c in enumerate(tail):
                    k = len(r)-degree+j
                    r[k] = (r[k]-leading*c) % prime
            if not any(r):
                raise ValueError(f"Unexpected monic factor {(tail, prime)}")
            tested += 1
    return tested


def main():
    q = (1, 2, 1, 0, -1, 0, 2, 4, 2)
    print("q, prime 3, monic candidates excluded:", primitive_irreducible(q, 3))
    primes = ((3, 2, 5), (5, 7, 3), (5, 2, 5))
    for m, n in product(range(3), repeat=2):
        s = (1, 0, 2, 2, 0, 3+m, 2+n)
        if m == n:
            polynomial = (1, -1, 3, -1, 1, 2+m)
            if tuple(a+b for a, b in zip((0,)+polynomial, polynomial+(0,))) != s:
                raise ValueError("Wrong diagonal decomposition")
            quotient = [0]*14
            for i, x in enumerate(q):
                for j, y in enumerate(polynomial):
                    quotient[i+j] += x*y
            if min(quotient) <= 0:
                raise ValueError("Invalid internal node count")
        else:
            polynomial = s
        p = primes[m][n]
        print(m, n, "prime", p, "monic candidates excluded:",
              primitive_irreducible(polynomial, p))
    print("PASS: all ten irreducibility certificates")


if __name__ == "__main__":
    main()
