module

public import Reciprocity.Jacobi

@[expose] public section

/-!
# The fourth power of the Gauss sum, and Frobenius

`χ` is the character of `ZMod p` induced by `(·/π)₄`, `π = a + bi`, `b` even, with values in `ℤ[i]`;
`h : ℤ[i] → R` is a ring hom into a field `R`, and `ψ` a primitive additive character of `ZMod p`
with values in `R`. With `g = g(χ_R, ψ)`, `χ_R = h ∘ χ`:

* `g⁴ = h(π)² p` (from `g² = J(χ_R, χ_R) g(χ_R²)`, `g(χ_R²)² = p` and `J = ±π`);
* in characteristic `q ≡ 1 (mod 4)`: `(h(π)² p)^((q-1)/4) = h(conj χ(q))`;
* in characteristic `q ≡ 3 (mod 4)`: `(h(π)² p)^((q+1)/4) = h(χ(q) χ(-1)) p`.
-/

noncomputable section

namespace Reciprocity

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

section Chi

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n)
include hab hp2 hχ

theorem chi_sq_eq {t : ZMod p} (ht : t ≠ 0) : χ t ^ 2 = 1 ∨ χ t ^ 2 = -1 := by
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ ht
  rw [hk, ← pow_mul, mul_comm, pow_mul, pow_two, gi_mul_gi]
  exact neg_one_pow_eq_or _ k

theorem exists_chi_sq_eq_neg_one : ∃ t : ZMod p, t ≠ 0 ∧ χ t ^ 2 = -1 := by
  by_contra hcon
  push Not at hcon
  apply chi_sq_ne_one hab hp2 hχ
  apply MulChar.ext
  intro t
  rw [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply t.isUnit]
  rcases chi_sq_eq hab hp2 hχ (Units.ne_zero t) with h | h
  · exact h
  · exact absurd h (hcon _ (Units.ne_zero t))

variable {R : Type*} [Field R] (h : GaussianInt →+* R)

theorem sq_ringHomComp_isQuadratic : ((χ ^ 2).ringHomComp h).IsQuadratic := by
  intro t
  by_cases ht : t = 0
  · left; rw [ht, MulChar.map_zero]
  right
  rw [MulChar.ringHomComp_apply, MulChar.pow_apply' χ two_ne_zero]
  rcases chi_sq_eq hab hp2 hχ ht with e | e
  · left; rw [e, map_one]
  · right; rw [e, map_neg, map_one]

theorem sq_ringHomComp_ne_one (h2 : (2 : R) ≠ 0) : (χ ^ 2).ringHomComp h ≠ 1 := by
  obtain ⟨t, ht, e⟩ := exists_chi_sq_eq_neg_one hab hp2 hχ
  intro hc
  have := congrArg (fun φ : MulChar (ZMod p) R => φ t) hc
  simp only [MulChar.ringHomComp_apply, MulChar.pow_apply' χ two_ne_zero, e, map_neg, map_one,
    MulChar.one_apply (Ne.isUnit ht)] at this
  exact h2 (by linear_combination -this)

theorem ringHomComp_ne_one (h2 : (2 : R) ≠ 0) : χ.ringHomComp h ≠ 1 := by
  intro hc
  apply sq_ringHomComp_ne_one hab hp2 hχ h h2
  rw [← MulChar.ringHomComp_pow, hc, one_pow]

/-- **`g⁴ = h(π)² p`.** -/
theorem gaussSum_pow_four (hb : 2 ∣ b) (h2 : (2 : R) ≠ 0) {ψ : AddChar (ZMod p) R}
    (hψ : ψ.IsPrimitive) :
    gaussSum (χ.ringHomComp h) ψ ^ 4 = h ⟨a, b⟩ ^ 2 * p := by
  set χR := χ.ringHomComp h
  have hsq : χR * χR = (χ ^ 2).ringHomComp h := by rw [pow_two, MulChar.ringHomComp_mul]
  have hne : χR * χR ≠ 1 := by rw [hsq]; exact sq_ringHomComp_ne_one hab hp2 hχ h h2
  have key := jacobiSum_mul_nontrivial hne ψ
  have hsq2 := gaussSum_sq (sq_ringHomComp_ne_one hab hp2 hχ h h2)
    (sq_ringHomComp_isQuadratic hab hp2 hχ h) hψ
  have hm1 : ((χ ^ 2).ringHomComp h) (-1) = 1 := by
    rw [MulChar.ringHomComp_apply, MulChar.pow_apply' χ two_ne_zero, ← map_pow,
      neg_one_sq, MulChar.map_one, map_one]
  rw [hm1, one_mul, ZMod.card] at hsq2
  have hJ : jacobiSum χR χR = h (jacobiSum χ χ) := jacobiSum_ringHomComp χ χ h
  rw [show gaussSum χR ψ ^ 4 = (gaussSum χR ψ * gaussSum χR ψ) ^ 2 by ring, ← key, hsq, mul_pow,
    hsq2, hJ, ← map_pow, jacobiSum_sq hab hp2 hχ hb, map_pow]
  ring

variable (q : ℕ) [hq : Fact q.Prime] [CharP R q]

omit hab hp2 hχ in
/-- **Frobenius.** `χ_R^q(q) g^q = g(χ_R^q, ψ)` in characteristic `q`. -/
theorem gaussSum_frob_eq (ψ : AddChar (ZMod p) R) (hqp : (q : ZMod p) ≠ 0) :
    (χ.ringHomComp h ^ q) q * gaussSum (χ.ringHomComp h) ψ ^ q =
      gaussSum (χ.ringHomComp h ^ q) ψ := by
  set u : (ZMod p)ˣ := Units.mk0 _ hqp
  have := gaussSum_mulShift (χ.ringHomComp h ^ q) ψ u
  rw [gaussSum_frob q, AddChar.pow_mulShift]
  convert this using 3 <;> rfl

omit [CharP R q] in
theorem ringHomComp_pow_q_one (hq1 : q % 4 = 1) : χ.ringHomComp h ^ q = χ.ringHomComp h := by
  apply MulChar.ext
  intro t
  rw [MulChar.pow_apply' _ hq.out.ne_zero, MulChar.ringHomComp_apply, ← map_pow]
  congr 1
  have h4 := chi_pow_four hab hp2 hχ (Units.ne_zero t)
  conv_lhs => rw [← Nat.div_add_mod q 4, hq1, pow_add, pow_mul, h4, one_pow, one_mul, pow_one]

theorem ringHomComp_inv_apply (t : ZMod p) :
    (χ.ringHomComp h)⁻¹ t = h (star (χ t)) := by
  by_cases ht : t = 0
  · rw [ht, MulChar.map_zero, MulChar.map_zero, star_zero, map_zero]
  have hc : (χ.ringHomComp h) t ≠ 0 := by
    rw [MulChar.ringHomComp_apply]
    intro h0
    have h' := congrArg h (chi_mul_star hab hp2 hχ ht)
    rw [map_mul, h0, zero_mul, map_one] at h'
    exact zero_ne_one h'
  apply mul_right_cancel₀ hc
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Ne.isUnit ht),
    MulChar.ringHomComp_apply, ← map_mul, mul_comm, chi_mul_star hab hp2 hχ ht, map_one]

omit [CharP R q] in
theorem ringHomComp_pow_q_three (hq3 : q % 4 = 3) : χ.ringHomComp h ^ q = (χ.ringHomComp h)⁻¹ := by
  apply MulChar.ext
  intro t
  rw [MulChar.pow_apply' _ hq.out.ne_zero, MulChar.ringHomComp_apply, ← map_pow,
    ringHomComp_inv_apply hab hp2 hχ h]
  congr 1
  have h4 := chi_pow_four hab hp2 hχ (Units.ne_zero t)
  have hs := chi_mul_star hab hp2 hχ (Units.ne_zero t)
  have h3 : χ t ^ q = χ t ^ 3 := by
    conv_lhs => rw [← Nat.div_add_mod q 4, hq3, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [h3]
  have : χ t ^ 3 * χ t = star (χ t) * χ t := by
    rw [← pow_succ, h4, mul_comm, hs]
  have hne : χ t ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact zero_ne_one hs
  exact mul_right_cancel₀ hne this

omit hab hp2 hχ in
theorem p_ne_zero_R (hqp : (q : ZMod p) ≠ 0) : (p : R) ≠ 0 := by
  intro h0
  rw [CharP.cast_eq_zero_iff R q] at h0
  apply hqp
  rw [(Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h0, ZMod.natCast_self]

omit hab hp2 hχ in
theorem two_ne_zero_R (hq2 : q ≠ 2) : (2 : R) ≠ 0 := by
  intro h0
  have : ((2 : ℕ) : R) = 0 := by exact_mod_cast h0
  rw [CharP.cast_eq_zero_iff R q] at this
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp this)

/-- **Characteristic `q ≡ 1 (mod 4)`.** `(h(π)² p)^((q-1)/4) = h(conj χ(q))`. -/
theorem frob_one (hb : 2 ∣ b) (hq1 : q % 4 = 1) (hqp : (q : ZMod p) ≠ 0)
    {ψ : AddChar (ZMod p) R} (hψ : ψ.IsPrimitive) :
    (h ⟨a, b⟩ ^ 2 * p) ^ ((q - 1) / 4) = h (star (χ q)) := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero_R (R := R) q (by omega)
  set g := gaussSum (χ.ringHomComp h) ψ
  have hg : g ≠ 0 := gaussSum_ne_zero_of_nontrivial (by rw [ZMod.card]; exact p_ne_zero_R (R := R) q hqp)
    (ringHomComp_ne_one hab hp2 hχ h h2) hψ
  have hfrob := gaussSum_frob_eq (χ := χ) h q ψ hqp
  rw [ringHomComp_pow_q_one hab hp2 hχ h q hq1, MulChar.ringHomComp_apply] at hfrob
  have hq0 : (q : ZMod p) ≠ 0 := hqp
  have hs := chi_mul_star hab hp2 hχ hq0
  have h4 : 4 * ((q - 1) / 4) + 1 = q := by have := hq.out.two_le; omega
  have hs' : h (χ q) * h (star (χ q)) = 1 := by rw [← map_mul, hs, map_one]
  have hfrob' : h (χ q) * g ^ q = g := hfrob
  have e1 : h (χ q) * (g ^ 4) ^ ((q - 1) / 4) = 1 := by
    have hgq : g ^ q = (g ^ 4) ^ ((q - 1) / 4) * g := by
      rw [← pow_mul, ← pow_succ, h4]
    have : h (χ q) * (g ^ 4) ^ ((q - 1) / 4) * g = 1 * g := by
      rw [one_mul, mul_assoc, ← hgq, hfrob']
    exact mul_right_cancel₀ hg this
  rw [← gaussSum_pow_four hab hp2 hχ h hb h2 hψ]
  linear_combination h (star (χ q)) * e1 - (g ^ 4) ^ ((q - 1) / 4) * hs'

/-- **Characteristic `q ≡ 3 (mod 4)`.** `(h(π)² p)^((q+1)/4) = h(χ(q) χ(-1)) p`. -/
theorem frob_three (hb : 2 ∣ b) (hq3 : q % 4 = 3) (hqp : (q : ZMod p) ≠ 0)
    {ψ : AddChar (ZMod p) R} (hψ : ψ.IsPrimitive) :
    (h ⟨a, b⟩ ^ 2 * p) ^ ((q + 1) / 4) = h (χ q * χ (-1)) * p := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero_R (R := R) q (by omega)
  set χR := χ.ringHomComp h
  set g := gaussSum χR ψ
  have hne := ringHomComp_ne_one hab hp2 hχ h h2
  have hfrob := gaussSum_frob_eq (χ := χ) h q ψ hqp
  rw [ringHomComp_pow_q_three hab hp2 hχ h q hq3] at hfrob
  have hcard := gaussSum_mul_gaussSum_eq_card hne hψ
  rw [ZMod.card] at hcard
  have hshift := gaussSum_mulShift χR⁻¹ ψ (-1 : (ZMod p)ˣ)
  have hq0' : (((-1 : (ZMod p)ˣ)) : ZMod p) = -1 := by simp
  rw [hq0', ← AddChar.inv_mulShift] at hshift
  set X := gaussSum χR⁻¹ ψ⁻¹
  set G' := gaussSum χR⁻¹ ψ
  have hinv := ringHomComp_inv_apply hab hp2 hχ h
  have hq0 : (q : ZMod p) ≠ 0 := hqp
  have hs := chi_mul_star hab hp2 hχ hq0
  have hs' : h (χ q) * h (star (χ q)) = 1 := by rw [← map_mul, hs, map_one]
  have hm1 : star (χ (-1)) = χ (-1) := by
    rw [chi_neg_one hab hp2 hχ, star_pow, star_neg, star_one]
  rw [hinv, hm1] at hshift
  have hfrob' : h (star (χ q)) * g ^ q = G' := by
    rw [← hinv]; exact hfrob
  have e : h (star (χ q)) * g ^ (q + 1) = h (χ (-1)) * p := by
    rw [pow_succ, ← mul_assoc, hfrob', ← hshift, ← hcard]
    ring
  have h4 : 4 * ((q + 1) / 4) = q + 1 := by omega
  rw [← gaussSum_pow_four hab hp2 hχ h hb h2 hψ, ← pow_mul, h4, map_mul]
  linear_combination h (χ q) * e - g ^ (q + 1) * hs'

end Chi

end Reciprocity
