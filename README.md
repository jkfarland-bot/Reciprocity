# Reciprocity

Lean 4 / Mathlib formalization of rational quartic reciprocity over the Gaussian integers. The quartic residue symbol `(d/c)₄` is defined directly in `Z[i]`, with values in `Z[i]`, and the law comparing a rational prime `q` with a Gaussian prime `π` of degree one is proved by the Gauss sum route of Ireland and Rosen (*A Classical Introduction to Modern Number Theory*, 2nd ed., Springer, 1990, Chapter 9): the Jacobi sum `J(χ, χ) = ±π`, the identity `g⁴ = π² p` for the quartic Gauss sum, and the Frobenius in characteristic `q`. As a consequence the value of `(a/π)₄` is computed, which [QuarticGauss](https://github.com/jkfarland-bot/QuarticGauss) takes as a hypothesis.

## Statements

Definitions (`Reciprocity/Symbol.lean`): `gi = ⟨0, 1⟩`, the element `i`; `qexp c = (N(c) - 1)/4`; `qres c d`, the symbol `(d/c)₄`: `0` if `c ∣ d`, otherwise the element `u ∈ {1, i, -1, -i}` with `c ∣ d^Q - u`, `Q = qexp c`, and `0` if there is none.

For `π = a + bi` with `a² + b² = p` an odd prime (`Reciprocity/Main.lean`):

- `qres_euler`: `π ∣ d^((p-1)/4) - (d/π)₄` for every `d ∈ Z[i]`.
- `qres_mul`: `(dd'/π)₄ = (d/π)₄ (d'/π)₄`.
- `qres_neg_one`: `(-1/π)₄ = (-1)^((p-1)/4)`.
- `jacobiSum_qchar`: for `b` even, some character `χ` of `ZMod p` agrees with `(·/π)₄` on the integers, and its Jacobi sum `J(χ, χ)` is `π` or `-π`.
- `qres_inert`: for `b` even and a prime `q ≡ 3 (mod 4)`, `q ≠ p`: `(q/π)₄ (-1/π)₄ = (π/q)₄`.
- `qres_split`: for `b` even and a prime `q = c² + d² ≡ 1 (mod 4)`, `q ≠ p`: `(q/π)₄ = (π/λ)₄ (π/λ̄)₄`, `λ = c + di`.
- `qres_a`: for `b` even and `a ≡ 3 (mod 4)`: `(a/π)₄ = (-1)^((p-1)/4) i^((a² - 1)/4)`.
- `qres_a_pinned`: for `b` even, `a ≡ 3 (mod 4)` and `p ≡ 5 (mod 8)`: `(a/π)₄ = i^((p-1)/4 + 1)`.

The hypothesis `b` even replaces the primary normalization; the sign of `a` is free. Not formalized: the full law between two primary Gaussian primes, the supplement for `1 + i`, and the case `q = 2`.

## Route of proof

- `Symbol.lean`: the symbol at a residue field `f : Z[i] → K` with kernel `(c)` and `|K| = N(c)`: Euler's criterion, multiplicativity.
- `Residue.lean`: the residue fields `Z[i]/(π) ≅ ZMod p` and `Z[i]/(q) ≅ GaloisField q 2` for `q ≡ 3 (mod 4)`.
- `Character.lean`: the character `χ` of `ZMod p`, `χ(-1)`, `χ² ≠ 1`.
- `Jacobi.lean`: `π ∣ J`, `J J̄ = p`, `J ≡ 1 (mod 2)`, hence `J = ±π`.
- `Frobenius.lean`: `g⁴ = h(π)² p` for the Gauss sum in any field of characteristic `q` containing `i` and the `p`-th roots of unity, and the Frobenius `g^q = τ(χ^q, ψ^q)`, which gives `(h(π)² p)^((q-1)/4) = h(conj χ(q))` for `q ≡ 1 (mod 4)` and `(h(π)² p)^((q+1)/4) = h(χ(q) χ(-1)) p` for `q ≡ 3 (mod 4)`.
- `Rational.lean`, `Value.lean`: the field `FrobField p q` and the values of `χ` at the prime factors of `a`, then at `a`.
- `Laws.lean`: the inert and split laws, and `(d̄/c̄)₄ = conj((d/c)₄)`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 numerics/reciprocity_check.py
```

`Reciprocity/Challenge.lean` imports only Mathlib, restates the three definitions verbatim and states the 8 theorems; `Reciprocity/Solution.lean` proves each with the same name and type from the development. Lean's comparator (`scripts/verify-comparator.sh`, which needs bubblewrap) checks the 8 theorems listed in `comparator.json`, with the definitions their statements use, against the development, and replays the proofs in the Lean, nanoda and con-ron kernels. `comparator.json` lists no definition targets. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

The script in `numerics/` checks the statements on examples in exact integer arithmetic; `numerics/README.md` says what it tests. It is not part of the formal verification.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland, chose the scope and the route of proof, directed the work, and is responsible for the contents. No independent review of the statements has been made, and no external human reviewer has checked the formalization.
