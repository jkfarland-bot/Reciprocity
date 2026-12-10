# Numerical checks

`reciprocity_check.py` (Python 3, standard library only) checks the statements of `Reciprocity/Challenge.lean` from the definitions. It is not part of the formal verification. Output: `reciprocity_check_out.txt`.

```
python3 reciprocity_check.py > reciprocity_check_out.txt
```

The symbol `qres c d` is computed literally, as in `Reciprocity/Symbol.lean`, by the divisibility conditions on `d^Q` in `Z[i]`, `Q = (N(c) - 1)/4`. All arithmetic for the symbol is exact (Python integers); `c ∣ x` is tested as `x c̄ ≡ 0 (mod N(c))` componentwise.

For every prime `p ≡ 1 (mod 4)` with `5 ≤ p < 400` (37 primes) and every `π = a + bi` with `a² + b² = p` and `b` even (four per prime, both signs of `a` and `b`):

- `qres_euler` at six sample `d`, and `qres_mul` at eighteen sample pairs;
- `qres_neg_one`;
- `jacobiSum_qchar`: the Jacobi sum `Σ_x χ(x) χ(1 - x)` of `χ(n) = (n/π)₄` is `π` or `-π` (the first conjunct, that `χ` is a character of `ZMod p`, is covered only indirectly, by the `qres_mul` instances);
- `qres_a` when `a ≡ 3 (mod 4)`, and `qres_a_pinned` when moreover `p ≡ 5 (mod 8)`;
- for every prime `q < 120`, `q ≠ p`: `qres_inert` (`q ≡ 3 (mod 4)`) and `qres_split` (`q ≡ 1 (mod 4)`, at every `λ = c + di` with `c² + d² = q`);
- for `π` primary (`a + b ≡ 1 (mod 4)`, two per prime): `qres_one_add_gi` and `qres_two`.

`qres_reciprocity` is checked for every ordered pair of distinct primary primes among the 74 primary primes of degree one above and `-q` for the 15 primes `q ≡ 3 (mod 4)` below 120 (7,832 pairs, conjugate pairs included), with the norm `q²` for `-q`.

`gaussSum_quadraticChar` is checked for every odd prime below 400 (77 primes) in double precision, tolerance `1e-8`, the Legendre symbol computed by Euler's criterion.

The general statements are sampled only at these instances.

Usage: `python3 reciprocity_check.py [bound1] [bound2]`, defaults 400 and 120.
