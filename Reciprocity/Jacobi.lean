module

public import Reciprocity.Character

@[expose] public section

/-!
# The Jacobi sum of the quartic character is `±π`

For `π = a + bi` with `a² + b² = p` prime, `p ≠ 2`, `b` even, and `χ` the character of `ZMod p`
induced by `(·/π)₄` with values in `ℤ[i]`: `π ∣ J(χ, χ)` (a degree count), `J(χ, χ) conj(J(χ, χ)) = p`,
and `J(χ, χ) ≡ 1 (mod 2)`; hence `J(χ, χ) = ±π`.
-/

noncomputable section

namespace Reciprocity

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

section Jacobi

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n)
include hab hp2 hχ

omit hχ in
/-- `Σ_x x^Q (1 - x)^Q = 0` in `ZMod p`. -/
theorem sum_pow_mul_one_sub_pow :
    ∑ x : ZMod p, x ^ ((p - 1) / 4) * (1 - x) ^ ((p - 1) / 4) = 0 := by
  set Q := (p - 1) / 4
  have h4 : 4 * Q = p - 1 := by have := p_mod_four hab hp2; omega
  have hQ : 0 < Q := by have := hp.out.two_le; have := p_mod_four hab hp2; omega
  have expand : ∀ x : ZMod p, x ^ Q * (1 - x) ^ Q =
      ∑ m ∈ range (Q + 1), ((-1) ^ m * (Q.choose m : ZMod p)) * x ^ (Q + m) := by
    intro x
    rw [show (1 - x) = (-x) + 1 by ring, add_pow, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, neg_pow, pow_add]
    ring
  simp_rw [expand]
  rw [sum_comm]
  refine sum_eq_zero fun m hm => ?_
  rw [← mul_sum]
  have hm' : m ≤ Q := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) _ (by rw [ZMod.card]; omega), mul_zero]

/-- **`π` divides the Jacobi sum.** -/
theorem phi_jacobiSum : phi p a b hab (jacobiSum χ χ) = 0 := by
  unfold jacobiSum
  rw [map_sum]
  simp_rw [map_mul, phi_chi hab hp2 hχ]
  exact sum_pow_mul_one_sub_pow hab hp2

theorem toComplex_chi_inv (t : ZMod p) :
    (χ.ringHomComp GaussianInt.toComplex)⁻¹ t = GaussianInt.toComplex (star (χ t)) := by
  by_cases ht : t = 0
  · rw [ht, MulChar.map_zero, MulChar.map_zero, star_zero, map_zero]
  have hc : (χ.ringHomComp GaussianInt.toComplex) t ≠ 0 := by
    rw [MulChar.ringHomComp_apply]
    intro h
    have h' := congrArg GaussianInt.toComplex (chi_mul_star hab hp2 hχ ht)
    rw [map_mul, h, zero_mul, map_one] at h'
    exact zero_ne_one h'
  apply mul_right_cancel₀ hc
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Ne.isUnit ht),
    MulChar.ringHomComp_apply, ← map_mul, mul_comm, chi_mul_star hab hp2 hχ ht, map_one]

/-- **The norm of the Jacobi sum is `p`.** -/
theorem jacobiSum_mul_star : jacobiSum χ χ * star (jacobiSum χ χ) = p := by
  apply GaussianInt.toComplex_injective
  set χC := χ.ringHomComp GaussianInt.toComplex
  have hinj : Function.Injective GaussianInt.toComplex := GaussianInt.toComplex_injective
  have h1 : χC ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr (chi_ne_one hab hp2 hχ)
  have h2 : χC * χC ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr (by rw [← pow_two]; exact chi_sq_ne_one hab hp2 hχ)
  have hch : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.out.ne_zero.symm
  have key := jacobiSum_mul_jacobiSum_inv hch h1 h1 h2
  rw [jacobiSum_ringHomComp, ZMod.card] at key
  have hinv : jacobiSum χC⁻¹ χC⁻¹ = GaussianInt.toComplex (star (jacobiSum χ χ)) := by
    have hci : ∀ t, χC⁻¹ t = GaussianInt.toComplex (star (χ t)) := toComplex_chi_inv hab hp2 hχ
    unfold jacobiSum
    simp only [hci]
    rw [star_sum, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [star_mul', map_mul]
  rw [hinv] at key
  rw [map_mul, key, map_natCast]

/-- **The Jacobi sum is `≡ 1 (mod 2)`.** -/
theorem two_dvd_jacobiSum_sub_one : (2 : GaussianInt) ∣ jacobiSum χ χ - 1 := by
  classical
  set I2 := Ideal.span {(2 : GaussianInt)}
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  set h : ZMod p := (2 : ZMod p)⁻¹
  have h2h : (2 : ZMod p) * h = 1 := mul_inv_cancel₀ h2
  have hh : 1 - h = h := by linear_combination -h2h
  set F : ZMod p → GaussianInt := fun x => χ x * χ (1 - x)
  have hmk2 : Ideal.Quotient.mk I2 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 2)
  have hsum : ∑ x ∈ univ.erase h, Ideal.Quotient.mk I2 (F x) = 0 := by
    refine Finset.sum_involution (fun x _ => 1 - x) ?_ ?_ ?_ ?_
    · intro x _
      simp only [F, sub_sub_cancel]
      rw [← map_add, mul_comm (χ (1 - x)), ← two_mul, map_mul, hmk2, zero_mul]
    · intro x hx _ hne
      apply (mem_erase.mp hx).1
      have : (2 : ZMod p) * x = 1 := by linear_combination -hne
      exact eq_inv_of_mul_eq_one_right this
    · intro x hx
      refine mem_erase.mpr ⟨fun he => (mem_erase.mp hx).1 ?_, mem_univ _⟩
      linear_combination -he + hh
    · intro x _
      ring
  have hJ : Ideal.Quotient.mk I2 (jacobiSum χ χ) = Ideal.Quotient.mk I2 (F h) := by
    unfold jacobiSum
    rw [map_sum, ← Finset.add_sum_erase _ _ (mem_univ h), hsum, add_zero]
  have hh0 : h ≠ 0 := inv_ne_zero h2
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ hh0
  have hF : F h = (-1) ^ k := by
    simp only [F, hh, hk]
    rw [← mul_pow, gi_mul_gi]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hJ, hF, sub_eq_zero]
  rcases neg_one_pow_eq_or GaussianInt k with h1 | h1
  · rw [h1]
  · rw [h1, map_neg, map_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
    rw [show (2 : GaussianInt ⧸ I2) = Ideal.Quotient.mk I2 2 from (map_ofNat _ 2).symm]
    exact hmk2

/-- **The Jacobi sum is `±π`** for `b` even. -/
theorem jacobiSum_eq (hb : 2 ∣ b) :
    jacobiSum χ χ = ⟨a, b⟩ ∨ jacobiSum χ χ = -⟨a, b⟩ := by
  obtain ⟨e, he⟩ := (dvd_iff_phi hab _).mpr (phi_jacobiSum hab hp2 hχ)
  have hnormJ : (jacobiSum χ χ).norm = p := by
    have h := jacobiSum_mul_star hab hp2 hχ
    rw [← Zsqrtd.norm_eq_mul_conj] at h
    exact_mod_cast h
  have hnormπ : (⟨a, b⟩ : GaussianInt).norm = p := by
    simp only [Zsqrtd.norm_def]; linear_combination hab
  have hne : (e.norm) = 1 := by
    have := congrArg Zsqrtd.norm he
    rw [Zsqrtd.norm_mul, hnormJ, hnormπ] at this
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact (mul_eq_left₀ hp0).mp this.symm
  have ha : ¬ 2 ∣ a := by
    intro ha2
    have : (2 : ℤ) ∣ p := by rw [← hab]; exact dvd_add (dvd_pow ha2 two_ne_zero) (dvd_pow hb two_ne_zero)
    have h2p : (2 : ℕ) ∣ p := by exact_mod_cast this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2p).symm
  have hπ1 : (2 : GaussianInt) ∣ ⟨a, b⟩ - 1 := by
    have : ((2 : ℤ) : GaussianInt) ∣ ⟨a, b⟩ - 1 := by
      rw [Zsqrtd.intCast_dvd]
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one, sub_zero]
      exact ⟨by omega, hb⟩
    simpa using this
  have hJ1 := two_dvd_jacobiSum_sub_one hab hp2 hχ
  have he1 : (2 : GaussianInt) ∣ e - 1 := by
    have : jacobiSum χ χ - 1 - (⟨a, b⟩ - 1) * e = e - 1 := by rw [he]; ring
    rw [← this]
    exact dvd_sub hJ1 (dvd_mul_of_dvd_left hπ1 e)
  have he1' : ((2 : ℤ) : GaussianInt) ∣ e - 1 := by simpa using he1
  rw [Zsqrtd.intCast_dvd] at he1'
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one, sub_zero] at he1'
  have hn : e.re * e.re + e.im * e.im = 1 := by
    have := hne; simp only [Zsqrtd.norm_def] at this; linarith
  have him : e.im = 0 := by
    obtain ⟨k, hk⟩ := he1'.2
    rw [hk] at hn
    have h4 : 4 * (k * k) ≤ 1 := by nlinarith [mul_self_nonneg e.re]
    have hkk : 0 ≤ k * k := mul_self_nonneg k
    have : k * k = 0 := by omega
    rw [hk, mul_self_eq_zero.mp this, mul_zero]
  have hre : e.re = 1 ∨ e.re = -1 := by
    rw [him] at hn
    have : (e.re - 1) * (e.re + 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hre with h | h
  · left
    rw [he, show e = 1 from Zsqrtd.ext h him, mul_one]
  · right
    rw [he, show e = -1 from Zsqrtd.ext h (by simp [him]), mul_neg_one]

/-- `J(χ, χ)² = π²`. -/
theorem jacobiSum_sq (hb : 2 ∣ b) : jacobiSum χ χ ^ 2 = (⟨a, b⟩ : GaussianInt) ^ 2 := by
  rcases jacobiSum_eq hab hp2 hχ hb with h | h <;> rw [h]
  ring

end Jacobi

end Reciprocity
