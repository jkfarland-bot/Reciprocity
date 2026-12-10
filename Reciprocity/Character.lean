module

public import Reciprocity.Residue

@[expose] public section

/-!
# The quartic character of a prime of degree one

For `c = a + bi` with `a² + b² = p` prime, `p ≠ 2`, the symbol `(·/c)₄` on the integers is a
character `χ` of `ZMod p` with values in `ℤ[i]`: `phi(χ(t)) = t^Q` (Euler), `χ⁴ = 1`, `χ² ≠ 1`,
`χ(-1) = (-1)^Q`, and `χ(t) conj(χ(t)) = 1` for `t ≠ 0`.
-/

noncomputable section

namespace Reciprocity

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

theorem phi_intCast_val (hab : a ^ 2 + b ^ 2 = p) (t : ZMod p) :
    phi p a b hab (((t.val : ℤ)) : GaussianInt) = t := by
  rw [phi_intCast]; simp

omit hp in
theorem qexp_eq' (hab : a ^ 2 + b ^ 2 = p) : qexp ⟨a, b⟩ = (p - 1) / 4 := by
  have : (⟨a, b⟩ : GaussianInt).norm = p := by
    simp only [Zsqrtd.norm_def]
    linear_combination hab
  simp [qexp, this]

/-- **The symbol restricts to a character of `ZMod p`.** -/
theorem exists_chi (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    ∃ χ : MulChar (ZMod p) GaussianInt, ∀ n : ℤ, χ n = qres ⟨a, b⟩ n := by
  have hf := isResidueField_phi hab hp2
  set f : ZMod p → GaussianInt := fun t => qres ⟨a, b⟩ ((t.val : ℤ) : GaussianInt)
  have f1 : f 1 = 1 := by
    show qres ⟨a, b⟩ (((1 : ZMod p).val : ℤ) : GaussianInt) = 1
    rw [hf.qres_congr (d' := 1) (by rw [phi_intCast_val, map_one])]
    have := hf.qres_eq_pow (d := 1) (k := 0) (by rw [map_one]; exact one_ne_zero) (by simp)
    simpa using this
  have fmul : ∀ s t, f (s * t) = f s * f t := by
    intro s t
    show qres ⟨a, b⟩ (((s * t).val : ℤ) : GaussianInt) =
      qres ⟨a, b⟩ ((s.val : ℤ) : GaussianInt) * qres ⟨a, b⟩ ((t.val : ℤ) : GaussianInt)
    rw [← hf.qres_mul]
    apply hf.qres_congr
    rw [map_mul, phi_intCast_val, phi_intCast_val, phi_intCast_val]
  have fnu : ∀ t : ZMod p, ¬ IsUnit t → f t = 0 := by
    intro t ht
    have h0 : t = 0 := by
      by_contra h
      exact ht (Ne.isUnit h)
    show qres ⟨a, b⟩ ((t.val : ℤ) : GaussianInt) = 0
    exact hf.qres_zero (by rw [phi_intCast_val, h0])
  let χ : MulChar (ZMod p) GaussianInt :=
    { toFun := f, map_one' := f1, map_mul' := fmul, map_nonunit' := fnu }
  refine ⟨χ, fun n => ?_⟩
  show qres ⟨a, b⟩ ((((n : ZMod p)).val : ℤ) : GaussianInt) = qres ⟨a, b⟩ n
  apply hf.qres_congr
  rw [phi_intCast_val, phi_intCast]

section Chi

variable (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt}
  (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n)
include hab hp2 hχ

theorem chi_phi (x : GaussianInt) : χ (phi p a b hab x) = qres ⟨a, b⟩ x := by
  have h := hχ ((phi p a b hab x).val : ℤ)
  rw [show (((phi p a b hab x).val : ℤ) : ZMod p) = phi p a b hab x by simp] at h
  rw [h]
  exact (isResidueField_phi hab hp2).qres_congr (by rw [phi_intCast_val])

omit hab hp2 in
theorem chi_eq_qres (t : ZMod p) : χ t = qres ⟨a, b⟩ ((t.val : ℤ) : GaussianInt) := by
  have h := hχ (t.val : ℤ)
  rwa [show ((t.val : ℤ) : ZMod p) = t by simp] at h

/-- **Euler's criterion for `χ`.** `phi(χ(t)) = t^Q`. -/
theorem phi_chi (t : ZMod p) : phi p a b hab (χ t) = t ^ ((p - 1) / 4) := by
  rw [chi_eq_qres hχ, (isResidueField_phi hab hp2).map_qres, phi_intCast_val, qexp_eq' hab]

theorem chi_eq_pow {t : ZMod p} (ht : t ≠ 0) : ∃ k : ℕ, χ t = gi ^ k := by
  have hf := isResidueField_phi hab hp2
  obtain ⟨k, hk⟩ := hf.exists_pow (t := t) ht
  refine ⟨k, ?_⟩
  rw [chi_eq_qres hχ]
  exact hf.qres_eq_pow (by rwa [phi_intCast_val]) (by rw [phi_intCast_val]; exact hk)

theorem chi_mul_star {t : ZMod p} (ht : t ≠ 0) : χ t * star (χ t) = 1 := by
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ ht
  rw [hk, star_pow, ← mul_pow, show gi * star gi = 1 by decide, one_pow]

theorem chi_pow_four {t : ZMod p} (ht : t ≠ 0) : χ t ^ 4 = 1 := by
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ ht
  rw [hk, ← pow_mul, mul_comm, pow_mul, gi_pow_four, one_pow]

/-- `χ(-1) = (-1)^Q`. -/
theorem chi_neg_one : χ (-1) = (-1) ^ ((p - 1) / 4) := by
  have hf := isResidueField_phi hab hp2
  have h := hf.qres_eq_pow (d := -1) (k := 2 * ((p - 1) / 4))
    (by rw [map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)
    (by rw [map_neg, map_one, pow_mul, pow_two, map_gi_sq, qexp_eq' hab])
  rw [← chi_phi hab hp2 hχ, map_neg, map_one] at h
  rw [h, pow_mul, pow_two, gi_mul_gi]

theorem chi_sq_ne_one : χ ^ 2 ≠ 1 := by
  intro h
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨t, ht⟩ := FiniteField.exists_nonsquare hch
  have ht0 : t ≠ 0 := fun h0 => ht (by rw [h0]; exact ⟨0, by ring⟩)
  have he := (FiniteField.isSquare_iff hch ht0).not.mp ht
  apply he
  have h1 : χ t ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ two_ne_zero, h, MulChar.one_apply (Ne.isUnit ht0)]
  have h2 := congrArg (phi p a b hab) h1
  rw [map_pow, phi_chi hab hp2 hχ, map_one, ← pow_mul] at h2
  rw [ZMod.card]
  have : (p - 1) / 4 * 2 = p / 2 := by
    have := p_mod_four hab hp2
    omega
  rwa [this] at h2

theorem chi_ne_one : χ ≠ 1 := by
  intro h
  apply chi_sq_ne_one hab hp2 hχ
  rw [h, one_pow]

end Chi

omit hp in
theorem hab_star (hab : a ^ 2 + b ^ 2 = p) : a ^ 2 + (-b) ^ 2 = p := by linear_combination hab

theorem iota_star : iota p a (-b) = -iota p a b := by
  unfold iota
  push_cast
  rw [inv_neg]
  ring

theorem phi_star (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    phi p a (-b) (hab_star hab) (star d) = phi p a b hab d := by
  rw [phi_apply, phi_apply, iota_star]
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring


end Reciprocity
