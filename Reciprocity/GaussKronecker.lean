module

public import Mathlib

@[expose] public section

/-!
# Kronecker's determination of the sign: the computation modulo `p`

For an odd prime `p` and `m = p/2`, with `L = Σ_t (t/p) X^t` and
`Π = ∏_{j<m} (X^(2j+1) - X^(p-(2j+1)))` in `ℤ[X]`: if `Π - ε L` vanishes at a primitive `p`-th root of
unity, `ε = ±1`, then `ε = 1`. Modulo `p` the cyclotomic polynomial is `(X - 1)^(p-1)`, so the
coefficient of `(X - 1)^m` in `Π - ε L` vanishes; it is `∏ (4j+2) + ε/m!`, and `(2m)! = -1`.
-/

noncomputable section

open Polynomial Finset

namespace Reciprocity

theorem prod_four_mul_add_two (m : ℕ) : (∏ j ∈ range m, (4 * j + 2)) * m.factorial = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.factorial_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, ← ih]
    ring

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_pow_card_sub_one_zmod : ∑ t : ZMod p, t ^ (p - 1) = -1 := by
  have h : ∀ t : ZMod p, t ^ (p - 1) = if t = 0 then 0 else 1 := fun t => by
    split_ifs with ht
    · rw [ht, zero_pow (by have := hp.out.two_le; omega)]
    · exact ZMod.pow_card_sub_one_eq_one ht
  simp only [h]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  have : (filter (fun t : ZMod p => ¬ t = 0) univ).card = p - 1 := by
    rw [filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [this, Nat.cast_sub hp.out.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- `Σ_t t^m (t)_m = -1` in `ZMod p`, `(t)_m` the falling factorial, `m = p/2`, `p` odd. -/
theorem sum_pow_mul_descPochhammer (hp2 : p ≠ 2) :
    ∑ t : ZMod p, t ^ (p / 2) * (descPochhammer (ZMod p) (p / 2)).eval t = -1 := by
  set m := p / 2
  have hm : 2 * m = p - 1 := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  set Q : (ZMod p)[X] := X ^ m * descPochhammer (ZMod p) m
  have hQm : Q.Monic := (monic_X_pow m).mul (monic_descPochhammer (ZMod p) m)
  have hQd : Q.natDegree = p - 1 := by
    rw [Monic.natDegree_mul (monic_X_pow m) (monic_descPochhammer (ZMod p) m), natDegree_X_pow,
      descPochhammer_natDegree]; omega
  have e : ∀ t : ZMod p, t ^ m * (descPochhammer (ZMod p) m).eval t = Q.eval t := fun t => by
    simp [Q, eval_mul]
  simp only [e]
  have e2 : ∀ t : ZMod p, Q.eval t = ∑ i ∈ range (p - 1 + 1), Q.coeff i * t ^ i := fun t => by
    rw [eval_eq_sum_range, hQd]
  simp only [e2]
  rw [sum_comm, sum_range_succ]
  simp only [← mul_sum]
  rw [sum_eq_zero (fun i hi => by
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; exact mem_range.mp hi), mul_zero]),
    zero_add, sum_pow_card_sub_one_zmod, ← hQd, hQm.coeff_natDegree, one_mul]

/-- `m! Σ_t (t/p) C(t, m) = -1` in `ZMod p`. -/
theorem factorial_mul_sum_legendre_choose (hp2 : p ≠ 2) :
    ((p / 2).factorial : ZMod p) * ∑ t : ZMod p, (legendreSym p t.val : ZMod p) * (t.val.choose (p / 2) : ZMod p) = -1 := by
  rw [mul_sum, ← sum_pow_mul_descPochhammer hp2]
  refine sum_congr rfl fun t _ => ?_
  rw [legendreSym.eq_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
  have : ((p / 2).factorial : ZMod p) * (t.val.choose (p / 2) : ZMod p) =
      (descPochhammer (ZMod p) (p / 2)).eval t := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← descPochhammer_eval_eq_descFactorial, ZMod.natCast_zmod_val]
  rw [← this]; ring

/-- `L = Σ_t (t/p) X^t`. -/
def gaussL (p : ℕ) [Fact p.Prime] : ℤ[X] := ∑ t : ZMod p, C (legendreSym p t.val) * X ^ t.val

/-- `Π = ∏_{j < p/2} (X^(2j+1) - X^(p-(2j+1)))`. -/
def gaussPi (p : ℕ) : ℤ[X] := ∏ j ∈ range (p / 2), (X ^ (2 * j + 1) - X ^ (p - (2 * j + 1)))

omit hp in
theorem prod_comp' {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (F : ι → R[X]) (q : R[X]) :
    (∏ j ∈ s, F j).comp q = ∏ j ∈ s, (F j).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, mul_comp, ih]

omit hp in
theorem sum_comp' {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (F : ι → R[X]) (q : R[X]) :
    (∑ j ∈ s, F j).comp q = ∑ j ∈ s, (F j).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_comp, ih]

theorem cyclotomic_zmod_eq : cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) := by
  have h1 := cyclotomic_prime_mul_X_sub_one (ZMod p) p
  have h2 : ((X : (ZMod p)[X]) - 1) ^ p = X ^ p - 1 := by rw [sub_pow_char, one_pow]
  have h3 : ((X : (ZMod p)[X]) - 1) ^ p = (X - 1) ^ (p - 1) * (X - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [← h2, h3] at h1
  exact mul_right_cancel₀ (X_sub_C_ne_zero 1) h1

/-- The coefficient of `X^m` in `Π(X+1)` modulo `p`. -/
theorem coeff_gaussPi (hp2 : p ≠ 2) :
    (((gaussPi p).map (Int.castRingHom (ZMod p))).comp (X + 1)).coeff (p / 2) =
      ((∏ j ∈ range (p / 2), (4 * j + 2) : ℕ) : ZMod p) := by
  set m := p / 2
  have hm : 2 * m + 1 = p := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  simp only [gaussPi, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X]
  rw [prod_comp']
  simp only [sub_comp, pow_comp, X_comp]
  set G : ℕ → (ZMod p)[X] := fun j => (X + 1) ^ (2 * j + 1) - (X + 1) ^ (p - (2 * j + 1))
  have hG : ∀ j, X ∣ G j := fun j => by
    rw [X_dvd_iff]; simp [G, coeff_X_add_one_pow]
  choose H hH using hG
  have e : (∏ j ∈ range m, G j) = X ^ m * ∏ j ∈ range m, H j := by
    rw [prod_congr rfl (fun j _ => hH j), prod_mul_distrib, prod_const, card_range]
  rw [show (∏ j ∈ range m, ((X + 1) ^ (2 * j + 1) - (X + 1) ^ (p - (2 * j + 1)) : (ZMod p)[X])) =
      ∏ j ∈ range m, G j from rfl, e]
  have e2 := coeff_X_pow_mul (∏ j ∈ range m, H j) m 0
  rw [zero_add] at e2
  rw [e2, coeff_zero_prod, Nat.cast_prod]
  refine prod_congr rfl fun j hj => ?_
  have hj' : 2 * j + 1 ≤ p := by have := mem_range.mp hj; omega
  have h1 : (H j).coeff 0 = (G j).coeff 1 := by rw [hH j, coeff_X_mul]
  rw [h1]
  simp only [G, coeff_sub, coeff_X_add_one_pow, Nat.choose_one_right]
  rw [Nat.cast_sub hj', ZMod.natCast_self]
  push_cast; ring

/-- The coefficient of `X^m` in `L(X+1)` modulo `p`. -/
theorem coeff_gaussL :
    (((gaussL p).map (Int.castRingHom (ZMod p))).comp (X + 1)).coeff (p / 2) =
      ∑ t : ZMod p, (legendreSym p t.val : ZMod p) * (t.val.choose (p / 2) : ZMod p) := by
  simp only [gaussL, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
  rw [sum_comp', finsetSum_coeff]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_one_pow]
  simp

/-- **Kronecker's argument.** If `Π - ε L` vanishes at a primitive `p`-th root of unity in `ℂ`,
`ε = ±1`, then `ε = 1`. -/
theorem kronecker_sign (hp2 : p ≠ 2) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : aeval ζ (gaussPi p - C ε * gaussL p) = 0) : ε = 1 := by
  set m := p / 2
  have hm : 2 * m + 1 = p := by have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le; omega
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hle : m + 1 ≤ p - 1 := by omega
  set f := gaussPi p - C ε * gaussL p
  have hdvd : cyclotomic p ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hζ hp.out.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.out.pos) h
  have hmap : cyclotomic p (ZMod p) ∣ f.map (Int.castRingHom (ZMod p)) := by
    rw [← map_cyclotomic p (Int.castRingHom (ZMod p))]
    exact Polynomial.map_dvd _ hdvd
  rw [cyclotomic_zmod_eq] at hmap
  have hm1 : ((X : (ZMod p)[X]) - 1) ^ (m + 1) ∣ f.map (Int.castRingHom (ZMod p)) :=
    dvd_trans (pow_dvd_pow _ hle) hmap
  obtain ⟨g, hg⟩ := hm1
  have hcomp : (f.map (Int.castRingHom (ZMod p))).comp (X + 1) = X ^ (m + 1) * g.comp (X + 1) := by
    rw [hg, mul_comp, pow_comp, sub_comp, X_comp, one_comp, add_sub_cancel_right]
  have hcoeff : ((f.map (Int.castRingHom (ZMod p))).comp (X + 1)).coeff m = 0 := by
    rw [hcomp]
    exact (X_pow_dvd_iff.mp (dvd_mul_right _ _)) m (by omega)
  simp only [f, Polynomial.map_sub, Polynomial.map_mul, map_C, sub_comp, mul_comp, C_comp,
    coeff_sub, coeff_C_mul] at hcoeff
  rw [coeff_gaussPi hp2, coeff_gaussL] at hcoeff
  have hw := factorial_mul_sum_legendre_choose (p := p) hp2
  have hf : ((∏ j ∈ range m, (4 * j + 2) : ℕ) : ZMod p) * (m.factorial : ZMod p) = -1 := by
    rw [← Nat.cast_mul, prod_four_mul_add_two, show 2 * m = p - 1 by omega, ZMod.wilsons_lemma]
  have key : ((Int.castRingHom (ZMod p)) ε) = 1 := by
    have := congrArg (· * (m.factorial : ZMod p)) hcoeff
    simp only [zero_mul, sub_mul] at this
    rw [hf, mul_assoc, mul_comm _ (m.factorial : ZMod p), hw] at this
    linear_combination this
  have : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  rcases hε with h1 | h1
  · exact h1
  · exfalso; rw [h1] at key; simp at key; exact ZMod.neg_one_ne_one key

end Reciprocity
