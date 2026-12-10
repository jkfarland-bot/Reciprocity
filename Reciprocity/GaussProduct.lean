module

public import Mathlib

@[expose] public section

/-!
# The product `P = ∏_{j < m} (ζ^(2j+1) - ζ^(p-(2j+1)))` and its square

For a primitive `p`-th root of unity `ζ` in a field, `∏_{k=1}^{p-1} (1 - ζ^k) = p` and, for `p` odd,
`∏_{k=1}^{p-1} (1 + ζ^k) = 1`; hence `P² = (-1)^m p`, `m = p/2`.
-/

noncomputable section

open Polynomial Finset

namespace Reciprocity

variable {K : Type*} [Field K] {p : ℕ} {ζ : K}

theorem geom_eq_prod (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) :
    ∑ i ∈ range p, (X : K[X]) ^ i = ∏ k ∈ range (p - 1), (X - C (ζ ^ (k + 1))) := by
  classical
  have himg : (range p).image (fun k => ζ ^ k) = nthRootsFinset p (1 : K) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := mem_image.mp hx
      exact (Polynomial.mem_nthRootsFinset hp (1 : K)).2
        (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro i hi j hj h
      exact hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) h
  have h1 := X_pow_sub_one_eq_prod hp hζ
  rw [← himg, prod_image (fun i hi j hj h => hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) h)] at h1
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp], prod_range_succ'] at h1
  simp only [pow_zero] at h1
  have h3 : (∑ i ∈ range p, (X : K[X]) ^ i) * (X - C 1) =
      (∏ k ∈ range (p - 1), (X - C (ζ ^ (k + 1)))) * (X - C 1) := by
    rw [C_1, geom_sum_mul, h1, C_1]
  exact mul_right_cancel₀ (X_sub_C_ne_zero (1 : K)) h3

theorem prod_one_sub_pow (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) :
    ∏ k ∈ range (p - 1), (1 - ζ ^ (k + 1)) = p := by
  have := congrArg (eval 1) (geom_eq_prod hp hζ)
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, eval_prod, eval_sub, eval_C] at this
  exact this.symm

theorem prod_one_add_pow (hp : p % 2 = 1) (hζ : IsPrimitiveRoot ζ p) :
    ∏ k ∈ range (p - 1), (1 + ζ ^ (k + 1)) = 1 := by
  have := congrArg (eval (-1)) (geom_eq_prod (by omega) hζ)
  simp only [eval_finsetSum, eval_pow, eval_X, eval_prod, eval_sub, eval_C] at this
  have hs : ∑ i ∈ range p, (-1 : K) ^ i = 1 := by
    obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := ⟨p / 2, by omega⟩
    rw [hn]
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
      rw [pow_succ, pow_succ, pow_mul]; simp [pow_succ, pow_mul]
  rw [hs] at this
  have e : ∏ k ∈ range (p - 1), (-1 - ζ ^ (k + 1)) = ∏ k ∈ range (p - 1), (1 + ζ ^ (k + 1)) := by
    rw [show ∏ k ∈ range (p - 1), (-1 - ζ ^ (k + 1)) = ∏ k ∈ range (p - 1), ((-1) * (1 + ζ ^ (k + 1))) by
      congr 1; ext k; ring, prod_mul_distrib, prod_const, card_range]
    rw [show p - 1 = 2 * (p / 2) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← e, ← this]

theorem prod_range_pairs (f : ℕ → K) (m : ℕ) :
    ∏ k ∈ range (2 * m), f (k + 1) = ∏ j ∈ range m, (f (2 * j + 1) * f (2 * m - 2 * j)) := by
  have h1 : ∀ n, ∏ k ∈ range (2 * n), f (k + 1) = ∏ j ∈ range n, (f (2 * j + 1) * f (2 * j + 2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        prod_range_succ, mul_assoc]
  rw [h1, prod_mul_distrib, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect (fun j => f (2 * m - 2 * j)) m]
  apply prod_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1; omega

/-- `P² = (-1)^m p` for `P = ∏_{j<m} (ζ^(2j+1) - ζ^(p-(2j+1)))`, `p = 2m+1`. -/
theorem prod_sq (hp : p % 2 = 1) (hζ : IsPrimitiveRoot ζ p) :
    (∏ j ∈ range (p / 2), (ζ ^ (2 * j + 1) - ζ ^ (p - (2 * j + 1)))) ^ 2 = (-1) ^ (p / 2) * p := by
  set m := p / 2
  have hm : p = 2 * m + 1 := by omega
  have hF := prod_range_pairs (fun k => (1 - ζ ^ k) * (1 + ζ ^ k)) m
  rw [show 2 * m = p - 1 by omega, prod_mul_distrib, prod_one_sub_pow (by omega) hζ,
    prod_one_add_pow hp hζ, mul_one] at hF
  rw [← prod_pow, hF, show ((-1 : K)) ^ m = ∏ j ∈ range m, (-1 : K) by rw [prod_const, card_range],
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hxy : ζ ^ (2 * j + 1) * ζ ^ (p - (2 * j + 1)) = 1 := by
    rw [← pow_add, show 2 * j + 1 + (p - (2 * j + 1)) = p by omega, hζ.pow_eq_one]
  rw [show p - 1 - 2 * j = p - (2 * j + 1) by omega]
  linear_combination (ζ ^ (2 * j + 1) * ζ ^ (p - (2 * j + 1)) - 1) * hxy

end Reciprocity
