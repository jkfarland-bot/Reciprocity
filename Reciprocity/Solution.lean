module

public import Reciprocity

public section

/-!
# Proved solution

Every statement of `Reciprocity/Challenge.lean` is proved, with the same name and type, in the
development `Reciprocity/` that this module imports; `Reciprocity/Main.lean` collects the final forms.
-/

noncomputable section

namespace Reciprocity

/-- **Euler's criterion.** For `p = a² + b²` an odd prime, `π = a + bi` divides
`d^((p-1)/4) - (d/π)₄` for every `d`. -/
theorem qres_euler {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (d : GaussianInt) : (⟨a, b⟩ : GaussianInt) ∣ d ^ ((p - 1) / 4) - qres ⟨a, b⟩ d := by
  apply qres_euler' (p := p) <;> assumption

/-- **Multiplicativity.** For `p = a² + b²` an odd prime, `(dd'/π)₄ = (d/π)₄ (d'/π)₄`. -/
theorem qres_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (d d' : GaussianInt) : qres ⟨a, b⟩ (d * d') = qres ⟨a, b⟩ d * qres ⟨a, b⟩ d' := by
  apply qres_mul' (p := p) <;> assumption

/-- **The first supplement.** `(-1/π)₄ = (-1)^((p-1)/4)`. -/
theorem qres_neg_one {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    qres ⟨a, b⟩ (-1) = (-1) ^ ((p - 1) / 4) := by
  apply qres_neg_one' (p := p) <;> assumption

/-- **The quartic character.** For `p = a² + b²` an odd prime with `b` even, `n ↦ (n/π)₄` on `ℤ`
factors through a multiplicative character `χ` of `ZMod p`, and its Jacobi sum is `J(χ, χ) = ±π`. -/
theorem jacobiSum_qchar {p : ℕ} [Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) :
    ∃ χ : MulChar (ZMod p) GaussianInt, (∀ n : ℤ, χ n = qres ⟨a, b⟩ n) ∧
      (jacobiSum χ χ = (⟨a, b⟩ : GaussianInt) ∨ jacobiSum χ χ = -(⟨a, b⟩ : GaussianInt)) := by
  apply jacobiSum_qchar' (p := p) <;> assumption

/-- **Rational quartic reciprocity, inert primes.** For `p = a² + b²` an odd prime with `b` even and
a prime `q ≡ 3 (mod 4)`, `q ≠ p`: `(q/π)₄ (-1/π)₄ = (π/q)₄`. -/
theorem qres_inert {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) (hqp : q ≠ p) :
    qres ⟨a, b⟩ (q : GaussianInt) * qres ⟨a, b⟩ (-1) = qres (q : GaussianInt) ⟨a, b⟩ := by
  apply qres_inert' (p := p) <;> assumption

/-- **Rational quartic reciprocity, split primes.** For `p = a² + b²` an odd prime with `b` even and
a prime `q = c² + d² ≡ 1 (mod 4)`, `q ≠ p`: `(q/π)₄ = (π/λ)₄ (π/λ̄)₄` with `λ = c + di`. -/
theorem qres_split {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) {q : ℕ} (hq : q.Prime) (hq1 : q % 4 = 1) (hqp : q ≠ p) {c d : ℤ}
    (hcd : c ^ 2 + d ^ 2 = q) :
    qres ⟨a, b⟩ (q : GaussianInt) = qres ⟨c, d⟩ ⟨a, b⟩ * qres ⟨c, -d⟩ ⟨a, b⟩ := by
  apply qres_split' (p := p) <;> assumption

/-- **Supplementary value of `(a/π)₄`.** If `p = a² + b²` is an odd prime with `b` even and
`a ≡ 3 (mod 4)`, then `(a/π)₄ = (-1)^((p-1)/4) i^((a²-1)/4)` for `π = a + bi`. -/
theorem qres_a {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) :
    qres ⟨a, b⟩ (a : GaussianInt) = (-1) ^ ((p - 1) / 4) * gi ^ ((a.natAbs ^ 2 - 1) / 4) := by
  apply qres_a' (p := p) <;> assumption

/-- **Pinned form.** For `p ≡ 5 (mod 8)` and `a ≡ 3 (mod 4)`: `(a/π)₄ = i^((p-1)/4 + 1)`. -/
theorem qres_a_pinned {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) :
    qres ⟨a, b⟩ (a : GaussianInt) = gi ^ ((p - 1) / 4 + 1) := by
  apply qres_a_pinned' (p := p) <;> assumption

/-- **The supplement for `1 + i`.** For `π = a + bi` primary of odd prime norm:
`((1+i)/π)₄ = i^((a - b - b² - 1)/4)`. -/
theorem qres_one_add_gi {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) (hpa : (a + b) % 4 = 1) :
    qres ⟨a, b⟩ (1 + gi) = ipow ((a - b - b ^ 2 - 1) / 4) := by
  apply qres_one_add_gi' (p := p) <;> assumption

/-- **The supplement for `2`.** For `π = a + bi` primary of odd prime norm: `(2/π)₄ = i^(ab/2)`. -/
theorem qres_two {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) (hpa : (a + b) % 4 = 1) :
    qres ⟨a, b⟩ 2 = ipow (a * b / 2) := by
  apply qres_two' (p := p) <;> assumption

/-- **The quartic reciprocity law.** For distinct primary primes `π`, `μ` of `ℤ[i]` (`Im` even,
`Re + Im ≡ 1 (mod 4)`): `(μ/π)₄ = (π/μ)₄ (-1)^(((N π - 1)/4)((N μ - 1)/4))`. -/
theorem qres_reciprocity {π μ : GaussianInt} (hπ : Prime π) (hμ : Prime μ) (pπ : IsPrimary π)
    (pμ : IsPrimary μ) (hne : π ≠ μ) :
    qres π μ = qres μ π * (-1) ^ (((π.norm.toNat - 1) / 4) * ((μ.norm.toNat - 1) / 4)) := by
  exact qres_reciprocity' hπ hμ pπ pμ hne

/-- **Gauss's theorem on the sign of the quadratic Gauss sum.** For an odd prime `p`:
`Σ_t (t/p) e(t/p) = √p` if `p ≡ 1 (mod 4)` and `i √p` if `p ≡ 3 (mod 4)`. -/
theorem gaussSum_quadraticChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      if p % 4 = 1 then ((Real.sqrt p : ℝ) : ℂ) else Complex.I * (Real.sqrt p : ℝ) := by
  exact gaussSum_quadraticChar' hp2

end Reciprocity
