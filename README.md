# Reciprocity

Companion paper: J. S. Farland, *Quartic reciprocity over the Gaussian integers and the sign of the quadratic Gauss sum, formalized in Lean* (Zenodo, 2026), doi:[10.5281/zenodo.25059245](https://doi.org/10.5281/zenodo.25059245).

Software archive: doi:[10.5281/zenodo.25058505](https://doi.org/10.5281/zenodo.25058505) (all versions; v1.0.0 is doi:[10.5281/zenodo.25058506](https://doi.org/10.5281/zenodo.25058506)).

Lean 4 / Mathlib formalization of quartic reciprocity over the Gaussian integers, with its supplementary laws, and of Gauss's theorem on the sign of the quadratic Gauss sum. The quartic residue symbol `(d/c)₄` is defined directly in `Z[i]`, with values in `Z[i]`. The law comparing a rational prime `q` with a Gaussian prime `π` of degree one is proved by the Gauss sum route of Ireland and Rosen (*A Classical Introduction to Modern Number Theory*, 2nd ed., Springer, 1990, Chapter 9); the supplements and the law between any two primary primes are derived from it. The value of `(a/π)₄`, which [QuarticGauss](https://github.com/jkfarland-bot/QuarticGauss) uses, is among the results.

## Statements

Definitions (restated verbatim in `Reciprocity/Challenge.lean`):
- `gi = ⟨0, 1⟩`, the element `i`; `qexp c = (N(c) - 1)/4`;
- `qres c d`, the symbol `(d/c)₄`: `0` if `c ∣ d`, otherwise the element `u ∈ {1, i, -1, -i}` with `c ∣ d^Q - u`, `Q = qexp c`, and `0` if there is none (`Reciprocity/Symbol.lean`);
- `ipow k = i^k` for an integer `k` (`Reciprocity/Primary.lean`);
- `IsPrimary π`: `Im π` even and `Re π + Im π ≡ 1 (mod 4)` (`Reciprocity/Unified.lean`).

The 12 compared theorems (`Reciprocity/Main.lean`). For `π = a + bi` with `a² + b² = p` an odd prime:

- `qres_euler`: `π ∣ d^((p-1)/4) - (d/π)₄` for every `d ∈ Z[i]`.
- `qres_mul`: `(dd'/π)₄ = (d/π)₄ (d'/π)₄`.
- `qres_neg_one`: `(-1/π)₄ = (-1)^((p-1)/4)`.
- `jacobiSum_qchar`: for `b` even, some character `χ` of `ZMod p` agrees with `(·/π)₄` on the integers, and `J(χ, χ)` is `π` or `-π`.
- `qres_inert`: for `b` even and a prime `q ≡ 3 (mod 4)`, `q ≠ p`: `(q/π)₄ (-1/π)₄ = (π/q)₄`.
- `qres_split`: for `b` even and a prime `q = c² + d² ≡ 1 (mod 4)`, `q ≠ p`: `(q/π)₄ = (π/λ)₄ (π/λ̄)₄`, `λ = c + di`.
- `qres_a`: for `b` even and `a ≡ 3 (mod 4)`: `(a/π)₄ = (-1)^((p-1)/4) i^((a² - 1)/4)`.
- `qres_a_pinned`: if moreover `p ≡ 5 (mod 8)`: `(a/π)₄ = i^((p-1)/4 + 1)`.
- `qres_one_add_gi`: for `π` primary: `((1+i)/π)₄ = i^((a - b - b² - 1)/4)`.
- `qres_two`: for `π` primary: `(2/π)₄ = i^(ab/2)`.
- `qres_reciprocity`, **the quartic reciprocity law**: for distinct primary primes `π`, `μ` of `Z[i]`, `(μ/π)₄ = (π/μ)₄ (-1)^(((N π - 1)/4)((N μ - 1)/4))`.
- `gaussSum_quadraticChar`, **Gauss's theorem on the sign of the quadratic Gauss sum**: for an odd prime `p`, `Σ_t (t/p) e(t/p) = √p` if `p ≡ 1 (mod 4)` and `i√p` if `p ≡ 3 (mod 4)`, with Mathlib's `gaussSum`, `quadraticChar` and `ZMod.stdAddChar`.

Quadratic reciprocity itself is in Mathlib (`legendreSym.quadratic_reciprocity`, with the supplements); it is used here, not reproved.

## Route of proof

- `Symbol.lean`, `Residue.lean`: the symbol at a residue field with kernel `(c)`; the residue fields `Z[i]/(π) ≅ ZMod p` and `Z[i]/(q) ≅ GaloisField q 2`.
- `Character.lean`, `Jacobi.lean`: the character `χ` of `ZMod p`; `J(χ, χ) = ±π`.
- `Frobenius.lean`, `Rational.lean`, `Laws.lean`: `g⁴ = π² p` for the quartic Gauss sum and the Frobenius `g^q = τ(χ^q, ψ^q)` in characteristic `q` (Ireland and Rosen, Chapter 9), giving the rational laws for inert and split `q`.
- `Value.lean`: `χ` at the divisors of `a`.
- `Congr.lean`, `Primary.lean`: if `q ∣ π - rε` with `q ∤ r`, the rational laws reduce `χ(q)` to the symbol of `ε` modulo `q`; values of the symbol of `i - 1`; induction over primary rational divisors.
- `Supplement.lean`: `a(1+i) ≡ a + b (mod π)`, and `π ≡ b(i - 1)` modulo each prime factor of `a + b`.
- `Law.lean`, `LawArith.lean`: for two primes of degree one, `aλ ≡ m = ac + bd (mod π)` and `cπ ≡ m (mod λ)`; at each prime factor `q₀` of `m`, `π ≡ r i λ (mod q₀)` relates the two characters; the exponents agree modulo 8. Also the cases `π` and `π̄`, `π` and `-q`, and two inert primes.
- `Unified.lean`: a primary prime is of odd prime norm or equal to `-q`, `q ≡ 3 (mod 4)`; the law for all pairs.
- `GaussProduct.lean`, `GaussKronecker.lean`, `GaussSign.lean`: Kronecker's proof (Ireland and Rosen, Chapter 6). For `P = ∏_{j<m} (ζ^(2j+1) - ζ^(-(2j+1)))`, `m = (p-1)/2`: `P² = (-1)^m p = g²` from `∏ (1 - ζ^k) = p` and `∏ (1 + ζ^k) = 1`, so `g = ±P`; modulo `p` the cyclotomic polynomial is `(X - 1)^(p-1)`, and the coefficient of `(X - 1)^m` in `Π - εL` together with Wilson's theorem gives `g = P`; the sines in `P = (2i)^m ∏ sin(2π(2j+1)/p)` change sign `⌊p/4⌋` times.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 numerics/reciprocity_check.py
```

`Reciprocity/Challenge.lean` imports only Mathlib, restates the five definitions verbatim and states the 12 theorems; `Reciprocity/Solution.lean` proves each with the same name and type from the development. Lean's comparator (`scripts/verify-comparator.sh`, which needs bubblewrap) checks the 12 theorems listed in `comparator.json`, with the definitions their statements use, against the development, and replays the proofs in the Lean, nanoda and con-ron kernels. `comparator.json` lists no definition targets. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

The script in `numerics/` checks the statements on examples in exact integer arithmetic; `numerics/README.md` says what it tests. It is not part of the formal verification.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland, chose the scope and the route of proof, directed the work, and is responsible for the contents. A separate instance of Claude Sonnet (Anthropic), with no part in writing the development, reviewed the twelve Challenge statements on 10 December 2026: it instantiated each at concrete values, checked the axioms, reran the comparator (output in `review/comparator_2026-12-10.log`) and the numerics, and recomputed the laws independently. Its report is `review/challenge_review_2026-12-10.md`; it found no error and required no change. No external human reviewer has checked the formalization.
