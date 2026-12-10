# Numerical checks

`reciprocity_check.py` (Python 3, standard library only) checks the statements of `Reciprocity/Challenge.lean` from the definitions. It is not part of the formal verification. Output: `reciprocity_check_out.txt`.

```
python3 reciprocity_check.py > reciprocity_check_out.txt
```

The symbol `qres c d` is computed literally, as in `Reciprocity/Symbol.lean`, by the divisibility conditions on `d^Q` in `Z[i]`, `Q = (N(c) - 1)/4`. All arithmetic is exact (Python integers); `c ∣ x` is tested as `x c̄ ≡ 0 (mod N(c))` componentwise.

For every prime `p ≡ 1 (mod 4)` with `5 ≤ p < 400` (37 primes) and every `π = a + bi` with `a² + b² = p` and `b` even (four per prime, both signs of `a` and `b`):

- `qres_euler` at six sample `d`, and `qres_mul` at eighteen sample pairs;
- `qres_neg_one`;
- `jacobiSum_qchar`: the Jacobi sum `Σ_x χ(x) χ(1 - x)` of `χ(n) = (n/π)₄` is `π` or `-π`;
- `qres_a` when `a ≡ 3 (mod 4)`, and `qres_a_pinned` when moreover `p ≡ 5 (mod 8)`;
- for every prime `q < 120`, `q ≠ p`: `qres_inert` (`q ≡ 3 (mod 4)`) and `qres_split` (`q ≡ 1 (mod 4)`, at every `λ = c + di` with `c² + d² = q`).

The general statements are sampled only at these instances.

Usage: `python3 reciprocity_check.py [bound1] [bound2]`, defaults 400 and 120.
