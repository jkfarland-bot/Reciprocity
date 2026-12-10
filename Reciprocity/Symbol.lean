module

public import Mathlib

@[expose] public section

/-!
# The quartic residue symbol with values in `ℤ[i]`

For `c ∈ ℤ[i]`, `qres c d` is the quartic residue symbol `(d/c)₄`: `0` if `c ∣ d`, and otherwise the
power of `i` congruent to `d^Q` modulo `c`, `Q = (N(c) - 1)/4`.

The general lemmas take a *residue field* of `c`: a finite field `K` and a ring hom
`f : ℤ[i] → K` with kernel `(c)` and `|K| = N(c)`. Then `f (d/c)₄ = f(d)^Q` (Euler's criterion),
the symbol is a power of `i` off `(c)`, and it is multiplicative.
-/

noncomputable section

namespace Reciprocity

/-- `i ∈ ℤ[i]`. -/
def gi : GaussianInt := ⟨0, 1⟩

/-- The exponent `(N(c) - 1)/4`. -/
def qexp (c : GaussianInt) : ℕ := (c.norm.toNat - 1) / 4

open Classical in
/-- The quartic residue symbol `(d/c)₄` with values in `ℤ[i]`. -/
def qres (c d : GaussianInt) : GaussianInt :=
  if c ∣ d then 0
  else if c ∣ d ^ qexp c - 1 then 1
  else if c ∣ d ^ qexp c - ⟨0, 1⟩ then ⟨0, 1⟩
  else if c ∣ d ^ qexp c + 1 then -1
  else if c ∣ d ^ qexp c + ⟨0, 1⟩ then ⟨0, -1⟩
  else 0

theorem gi_mul_gi : gi * gi = -1 := by decide

theorem gi_pow_four : gi ^ 4 = 1 := by decide

theorem neg_gi : (⟨0, -1⟩ : GaussianInt) = -gi := by decide

section ResidueField

variable {c : GaussianInt} {K : Type*} [Field K] [Fintype K] (f : GaussianInt →+* K)

/-- The hypotheses on a residue field `f : ℤ[i] → K` of `c`. -/
structure IsResidueField (c : GaussianInt) (f : GaussianInt →+* K) : Prop where
  ker : ∀ d, c ∣ d ↔ f d = 0
  card : Fintype.card K = c.norm.toNat
  two : (2 : K) ≠ 0

variable {f}

omit [Fintype K] in
theorem map_gi_sq (f : GaussianInt →+* K) : f gi * f gi = -1 := by
  rw [← map_mul, gi_mul_gi, map_neg, map_one]

omit [Fintype K] in
theorem map_gi_ne_zero (f : GaussianInt →+* K) : f gi ≠ 0 := by
  intro h
  have := map_gi_sq f
  rw [h, mul_zero] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

theorem IsResidueField.one_ne_neg_one (hf : IsResidueField c f) : (1 : K) ≠ -1 := by
  intro h
  apply hf.two
  linear_combination h

theorem IsResidueField.four_dvd (hf : IsResidueField c f) : 4 ∣ Fintype.card K - 1 := by
  classical
  set u : Kˣ := Units.mk0 (f gi) (map_gi_ne_zero f)
  have hu4 : u ^ (2 ^ 2) = 1 := by
    ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← map_pow, show (2 : ℕ) ^ 2 = 4 by norm_num, gi_pow_four, map_one]
  have hu2 : ¬ u ^ (2 ^ 1) = 1 := by
    intro h
    have h' := congrArg Units.val h
    simp only [u, Units.val_mk0, Units.val_one, pow_one, pow_two, Units.val_mul] at h'
    rw [map_gi_sq f] at h'
    exact hf.one_ne_neg_one h'.symm
  have ho : orderOf u = 2 ^ 2 := orderOf_eq_prime_pow hu2 hu4
  have := orderOf_dvd_card (x := u)
  rw [ho, Fintype.card_units] at this
  simpa using this

theorem IsResidueField.card_four (hf : IsResidueField c f) : 4 * qexp c = Fintype.card K - 1 := by
  have h := hf.four_dvd
  unfold qexp
  rw [← hf.card]
  omega

theorem IsResidueField.qexp_pos (hf : IsResidueField c f) : 0 < qexp c := by
  have h2 : 1 < Fintype.card K := Fintype.one_lt_card
  have := hf.four_dvd
  have := hf.card_four
  omega

theorem IsResidueField.dvd_iff (hf : IsResidueField c f) (d u : GaussianInt) :
    c ∣ d ^ qexp c - u ↔ f d ^ qexp c = f u := by
  rw [hf.ker, map_sub, map_pow, sub_eq_zero]

theorem IsResidueField.dvd_add_iff (hf : IsResidueField c f) (d u : GaussianInt) :
    c ∣ d ^ qexp c + u ↔ f d ^ qexp c = -f u := by
  rw [hf.ker, map_add, map_pow, add_eq_zero_iff_eq_neg]

/-- The symbol depends only on the residue. -/
theorem IsResidueField.qres_congr (hf : IsResidueField c f) {d d' : GaussianInt} (h : f d = f d') :
    qres c d = qres c d' := by
  classical
  have hk := hf.ker
  simp only [qres, hk, map_sub, map_add, map_pow, h]

theorem IsResidueField.qres_zero (hf : IsResidueField c f) {d : GaussianInt} (hd : f d = 0) :
    qres c d = 0 := by
  simp [qres, (hf.ker d).mpr hd]

/-- The symbol at a residue whose `Q`-th power is `f(i)^k`. -/
theorem IsResidueField.qres_eq_pow (hf : IsResidueField c f) {d : GaussianInt} (hd : f d ≠ 0)
    {k : ℕ} (hk : f d ^ qexp c = f gi ^ k) : qres c d = gi ^ k := by
  classical
  have hi := map_gi_sq f
  have h1 := hf.one_ne_neg_one
  have h2 := hf.two
  set ι := f gi
  have hi4 : ι ^ 4 = 1 := by linear_combination (ι * ι - 1) * hi
  have hk' : ι ^ k = ι ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hi4, one_pow, one_mul]
  have hI : gi ^ k = gi ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, gi_pow_four, one_pow, one_mul]
  have hι1 : ι ≠ 1 := fun h => h1 (by rw [← hi, h]; ring)
  have hιm1 : ι ≠ -1 := fun h => h1 (by rw [← hi, h]; ring)
  have hιι : -ι ≠ ι := fun h => by
    have : (2 : K) * ι = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact map_gi_ne_zero f h'
  have hB : (-1 : K) ≠ 1 := fun h => h1 h.symm
  have hC : (-1 : K) ≠ ι := fun h => hιm1 h.symm
  have hD : -ι ≠ 1 := fun h => hιm1 (by linear_combination -h)
  have hD' : -ι ≠ -1 := fun h => hι1 (by linear_combination -h)
  have e2 : ι ^ 2 = -1 := by rw [pow_two, hi]
  have e3 : ι ^ 3 = -ι := by linear_combination ι * hi
  have g2 : gi ^ 2 = -1 := by rw [pow_two, gi_mul_gi]
  have g3 : gi ^ 3 = ⟨0, -1⟩ := by decide
  have hgi : (⟨0, 1⟩ : GaussianInt) = gi := rfl
  have hιdef : f gi = ι := rfl
  simp only [qres, hf.dvd_iff, hf.dvd_add_iff, map_one, hgi, hιdef, hk, hd, (hf.ker d), ite_false, hI, hk']
  have hlt : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 4)
  · simp
  · simp [hι1]
  · simp [e2, hB, hC, g2]
  · simp [e3, g3, hD, hιι, hD']

/-- Every nonzero residue has `Q`-th power a power of `f(i)` (Fermat). -/
theorem IsResidueField.exists_pow (hf : IsResidueField c f) {t : K} (ht : t ≠ 0) :
    ∃ k : ℕ, t ^ qexp c = f gi ^ k := by
  have hi := map_gi_sq f
  set ι := f gi
  set y := t ^ qexp c
  have hy : y ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, hf.card_four]
    exact FiniteField.pow_card_sub_one_eq_one t ht
  have hprod : (y - 1) * (y + 1) * (y - ι) * (y + ι) = 0 := by
    linear_combination hy - (y ^ 2 - 1) * hi
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, by simpa [sub_eq_zero] using h⟩
      · exact ⟨2, by rw [pow_two, hi]; linear_combination h⟩
    · exact ⟨1, by rw [pow_one]; linear_combination h⟩
  · exact ⟨3, by linear_combination h - ι * hi⟩

/-- **Euler's criterion.** `f((d/c)₄) = f(d)^Q`. -/
theorem IsResidueField.map_qres (hf : IsResidueField c f) (d : GaussianInt) :
    f (qres c d) = f d ^ qexp c := by
  by_cases hd : f d = 0
  · rw [hf.qres_zero hd, hd, map_zero, zero_pow hf.qexp_pos.ne']
  obtain ⟨k, hk⟩ := hf.exists_pow hd
  rw [hf.qres_eq_pow hd hk, map_pow, hk]

/-- **Multiplicativity.** -/
theorem IsResidueField.qres_mul (hf : IsResidueField c f) (d d' : GaussianInt) :
    qres c (d * d') = qres c d * qres c d' := by
  by_cases hd : f d = 0
  · rw [hf.qres_zero hd, hf.qres_zero (by rw [map_mul, hd, zero_mul]), zero_mul]
  by_cases hd' : f d' = 0
  · rw [hf.qres_zero hd', hf.qres_zero (by rw [map_mul, hd', mul_zero]), mul_zero]
  obtain ⟨k, hk⟩ := hf.exists_pow hd
  obtain ⟨j, hj⟩ := hf.exists_pow hd'
  rw [hf.qres_eq_pow hd hk, hf.qres_eq_pow hd' hj,
    hf.qres_eq_pow (k := k + j) (by rw [map_mul]; exact mul_ne_zero hd hd')
      (by rw [map_mul, mul_pow, hk, hj, pow_add]), pow_add]

theorem IsResidueField.qres_pow_four (hf : IsResidueField c f) {d : GaussianInt} (hd : f d ≠ 0) :
    qres c d ^ 4 = 1 := by
  obtain ⟨k, hk⟩ := hf.exists_pow hd
  rw [hf.qres_eq_pow hd hk, ← pow_mul, mul_comm, pow_mul, gi_pow_four, one_pow]

set_option linter.unusedTactic false in
omit [Fintype K] in
/-- `f` is injective on the powers of `i`. -/
theorem gi_pow_inj (f : GaussianInt →+* K) (h2 : (2 : K) ≠ 0) {k j : ℕ} (h : f gi ^ k = f gi ^ j) :
    gi ^ k = gi ^ j := by
  have hi := map_gi_sq f
  have h1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  set ι := f gi
  have hi4 : ι ^ 4 = 1 := by linear_combination (ι * ι - 1) * hi
  have red : ∀ n : ℕ, ι ^ n = ι ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hi4, one_pow, one_mul]
  have redg : ∀ n : ℕ, gi ^ n = gi ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, gi_pow_four, one_pow, one_mul]
  have hι1 : ι ≠ 1 := fun h => h1 (by rw [← hi, h]; ring)
  have hιm1 : ι ≠ -1 := fun h => h1 (by rw [← hi, h]; ring)
  have hιι : -ι ≠ ι := fun h => by
    have : (2 : K) * ι = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact map_gi_ne_zero f h'
  have e2 : ι ^ 2 = -1 := by rw [pow_two, hi]
  have e3 : ι ^ 3 = -ι := by linear_combination ι * hi
  rw [red k, red j] at h
  rw [redg k, redg j]
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hj : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 4) <;> interval_cases (j % 4) <;> simp only [pow_zero, pow_one, e2, e3] at h ⊢ <;>
    first
    | rfl
    | exact absurd h hι1.symm
    | exact absurd h hι1
    | exact absurd h h1
    | exact absurd h h1.symm
    | exact absurd h hιm1.symm
    | exact absurd h hιm1
    | exact absurd h hιι
    | exact absurd h hιι.symm
    | exact absurd h (fun e => hιm1 (by linear_combination -e))
    | exact absurd h (fun e => hιm1 (by linear_combination e))
    | exact absurd h (fun e => hι1 (by linear_combination -e))
    | exact absurd h (fun e => hι1 (by linear_combination e))

theorem IsResidueField.pow_inj (hf : IsResidueField c f) {k j : ℕ} (h : f gi ^ k = f gi ^ j) :
    gi ^ k = gi ^ j := gi_pow_inj f hf.two h

end ResidueField

end Reciprocity
