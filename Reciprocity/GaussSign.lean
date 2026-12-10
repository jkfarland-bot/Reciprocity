module

public import Reciprocity.GaussKronecker
public import Reciprocity.GaussProduct

@[expose] public section

/-!
# The sign of the quadratic Gauss sum

**Gauss's theorem.** For an odd prime `p`, `Σ_t (t/p) e(t/p) = √p` if `p ≡ 1 (mod 4)` and `i√p` if
`p ≡ 3 (mod 4)`. Kronecker's proof (Ireland and Rosen, Chapter 6): with `ζ = e(1/p)` and
`P = ∏_{j<m} (ζ^(2j+1) - ζ^(-(2j+1)))`, `m = p/2`:
`P² = (-1)^m p = g²`, so `g = ±P` and Kronecker's argument fixes the sign `g = P`; and
`P = (2i)^m ∏ sin(2π(2j+1)/p)`, whose sines change sign `p/4` times.
-/

noncomputable section

open Complex Finset Polynomial
open scoped Real

namespace Reciprocity

/-- `ζ^a - ζ^(p-a) = 2i sin(2πa/p)` for `ζ = exp(2πi/p)`, `a ≤ p`. -/
theorem zeta_sub (p a : ℕ) (hp : p ≠ 0) (ha : a ≤ p) :
    exp (2 * π * I / p) ^ a - exp (2 * π * I / p) ^ (p - a) =
      2 * I * (Real.sin (2 * π * a / p) : ℂ) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [← exp_nat_mul, ← exp_nat_mul]
  have e1 : ((a : ℕ) : ℂ) * (2 * π * I / p) = ((2 * π * a / p : ℝ) : ℂ) * I := by
    push_cast; field_simp
  have e2 : ((p - a : ℕ) : ℂ) * (2 * π * I / p) = -(((2 * π * a / p : ℝ) : ℂ) * I) + 2 * π * I := by
    rw [Nat.cast_sub ha]; push_cast; field_simp; ring
  rw [e1, e2, exp_add, exp_two_pi_mul_I, mul_one, exp_mul_I, ← neg_mul, exp_mul_I, cos_neg, sin_neg,
    ← ofReal_sin]
  ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- The sines change sign `p/4` times: `(-1)^(p/4) ∏_{j<m} sin(2π(2j+1)/p) > 0`. -/
theorem sign_prod_sin (hp2 : p ≠ 2) :
    0 < (-1) ^ (p / 4) * ∏ j ∈ range (p / 2), Real.sin (2 * π * (2 * j + 1 : ℕ) / p) := by
  set m := p / 2
  have hm : p = 2 * m + 1 := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  set c := p / 4
  have hc : c ≤ m := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [show m = (m - c) + c by omega, prod_range_add]
  have hpos : 0 < ∏ j ∈ range (m - c), Real.sin (2 * π * (2 * j + 1 : ℕ) / p) := by
    apply prod_pos
    intro j hj
    have hj' := mem_range.mp hj
    have hlt : 2 * (2 * j + 1) < p := by omega
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hpr]
      have : ((2 * (2 * j + 1) : ℕ) : ℝ) < p := by exact_mod_cast hlt
      push_cast at this ⊢
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr this)]
  have hneg : 0 < (-1) ^ c * ∏ j ∈ range c, Real.sin (2 * π * (2 * (m - c + j) + 1 : ℕ) / p) := by
    rw [show ((-1 : ℝ)) ^ c = ∏ j ∈ range c, (-1 : ℝ) by rw [prod_const, card_range],
      ← prod_mul_distrib]
    apply prod_pos
    intro j hj
    have hj' := mem_range.mp hj
    have hgt : p < 2 * (2 * (m - c + j) + 1) := by omega
    have hlt : 2 * (m - c + j) + 1 < p := by omega
    set x := 2 * π * ((2 * (m - c + j) + 1 : ℕ) : ℝ) / p
    have h1 : π < x := by
      rw [lt_div_iff₀ hpr]
      have : (p : ℝ) < ((2 * (2 * (m - c + j) + 1) : ℕ) : ℝ) := by exact_mod_cast hgt
      push_cast at this ⊢
      nlinarith [Real.pi_pos]
    have h2 : x < 2 * π := by
      rw [div_lt_iff₀ hpr]
      have : (((2 * (m - c + j) + 1) : ℕ) : ℝ) < p := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    have : 0 < Real.sin (x - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  have := mul_pos hpos hneg
  calc (0 : ℝ) < _ := this
    _ = _ := by ring

theorem I_pow_sign (hp2 : p ≠ 2) :
    I ^ (p / 2) * (-1) ^ (p / 4) = if p % 4 = 1 then (1 : ℂ) else I := by
  have hodd : p % 2 = 1 := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), show p / 2 = 2 * (p / 4) by omega, pow_mul, I_sq, ← mul_pow]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show p / 2 = 2 * (p / 4) + 1 by omega, pow_succ, pow_mul, I_sq]
    rw [mul_comm ((-1 : ℂ) ^ (p / 4) * I), ← mul_assoc, ← mul_pow]; simp

/-- **The value of the product.** `∏_{j<m} (ζ^(2j+1) - ζ^(p-(2j+1)))` is `√p` or `i√p`. -/
theorem prod_value (hp2 : p ≠ 2) :
    ∏ j ∈ range (p / 2), (exp (2 * π * I / p) ^ (2 * j + 1) - exp (2 * π * I / p) ^ (p - (2 * j + 1))) =
      if p % 4 = 1 then ((Real.sqrt p : ℝ) : ℂ) else I * (Real.sqrt p : ℝ) := by
  set m := p / 2
  have hodd : p % 2 = 1 := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hζ := isPrimitiveRoot_exp p hp0
  set S : ℝ := ∏ j ∈ range m, Real.sin (2 * π * (2 * j + 1 : ℕ) / p)
  have hP : ∏ j ∈ range m, (exp (2 * π * I / p) ^ (2 * j + 1) - exp (2 * π * I / p) ^ (p - (2 * j + 1))) =
      (2 * I) ^ m * (S : ℂ) := by
    rw [prod_congr rfl (fun j hj => zeta_sub p (2 * j + 1) hp0 (by have := mem_range.mp hj; omega)),
      prod_mul_distrib, prod_const, card_range, ofReal_prod]
  have hsq := prod_sq hodd hζ
  rw [hP] at hsq
  have h4 : ((4 : ℝ) ^ m * S ^ 2 : ℝ) = p := by
    have e : ((2 * I) ^ m * (S : ℂ)) ^ 2 = (-1) ^ m * (((4 : ℝ) ^ m * S ^ 2 : ℝ) : ℂ) := by
      have hI : ((2 : ℂ) * I) ^ 2 = (-1) * 4 := by rw [mul_pow, I_sq]; norm_num
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hI, mul_pow]
      push_cast; ring
    rw [e] at hsq
    have h1 : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have := mul_left_cancel₀ h1 hsq
    exact_mod_cast this
  set T : ℝ := 2 ^ m * ((-1) ^ (p / 4) * S)
  have hT : 0 < T := mul_pos (by positivity) (sign_prod_sin hp2)
  have hT2 : T = Real.sqrt p := by
    have ha : (((-1 : ℝ)) ^ (p / 4)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hb : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← h4, show (4 : ℝ) ^ m * S ^ 2 = T ^ 2 by
      simp only [T]; rw [mul_pow, mul_pow, ha, hb]; ring]
    exact (Real.sqrt_sq hT.le).symm
  rw [hP]
  have e : (2 * I) ^ m * (S : ℂ) = I ^ m * (-1) ^ (p / 4) * (T : ℂ) := by
    simp only [T]; push_cast
    rw [mul_pow]
    have : ((-1 : ℂ)) ^ (p / 4) * (-1) ^ (p / 4) = 1 := by rw [← mul_pow]; simp
    linear_combination (-(I ^ m * 2 ^ m * (S : ℂ))) * this
  rw [e, I_pow_sign hp2, hT2]
  split_ifs <;> ring

/-- `Σ_t (t/p) ζ^t` is the Gauss sum of the quadratic character. -/
theorem aeval_gaussL :
    aeval (exp (2 * π * I / p)) (gaussL p) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  unfold gaussL gaussSum
  rw [map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, MulChar.ringHomComp_apply, ZMod.stdAddChar_apply,
    ZMod.toCircle_apply, ← exp_nat_mul]
  simp only [legendreSym, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 2
  ring

/-- **Gauss's theorem on the sign of the quadratic Gauss sum.** For an odd prime `p`,
`Σ_t (t/p) e(t/p) = √p` if `p ≡ 1 (mod 4)` and `= i √p` if `p ≡ 3 (mod 4)`. -/
theorem gaussSum_quadraticChar_main (hp2 : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      if p % 4 = 1 then ((Real.sqrt p : ℝ) : ℂ) else I * (Real.sqrt p : ℝ) := by
  have hodd : p % 2 = 1 := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hζ := isPrimitiveRoot_exp p hp0
  set g := gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar
  set P := ∏ j ∈ range (p / 2), (exp (2 * π * I / p) ^ (2 * j + 1) - exp (2 * π * I / p) ^ (p - (2 * j + 1)))
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hg2 : g ^ 2 = (-1) ^ (p / 2) * p := by
    rw [gaussSum_sq ((MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).mpr (quadraticChar_ne_one hr))
      ((quadraticChar_isQuadratic (ZMod p)).comp _) (ZMod.isPrimitive_stdAddChar p),
      MulChar.ringHomComp_apply, quadraticChar_neg_one hr, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h), show p / 2 = 2 * (p / 4) by omega, pow_mul]; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show p / 2 = 2 * (p / 4) + 1 by omega, pow_succ,
        pow_mul]; simp
  have hP2 : P ^ 2 = (-1) ^ (p / 2) * p := prod_sq hodd hζ
  have hPa : aeval (exp (2 * π * I / p)) (gaussPi p) = P := by
    simp [gaussPi, P, map_prod]
  have hgP : g = P := by
    have : (g - P) * (g + P) = 0 := by linear_combination hg2 - hP2
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hk := kronecker_sign hp2 hζ (ε := -1) (Or.inr rfl)
        (by rw [map_sub, map_mul, aeval_C, hPa, aeval_gaussL]; simp; linear_combination h)
      norm_num at hk
  rw [hgP]
  exact prod_value hp2

end Reciprocity
