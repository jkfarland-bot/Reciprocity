module

public import Reciprocity.Symbol

@[expose] public section

/-!
# Residue fields of the primes of `ℤ[i]`

* Degree one: for `c = a + bi` with `a² + b² = p` prime, `p ≠ 2`, the map
  `phi : ℤ[i] → ZMod p`, `x + yi ↦ x + yι` with `ι = -a/b`, is a residue field of `c`.
* Degree two: for a prime `q ≡ 3 (mod 4)`, a map `ℤ[i] → GaloisField q 2` sending `i` to a square
  root of `-1` is a residue field of `q`.
-/

noncomputable section

namespace Reciprocity

section DegreeOne

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

theorem b_ne_zero (hab : a ^ 2 + b ^ 2 = p) : (b : ZMod p) ≠ 0 := by
  intro hb
  have hb' : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  have ha2 : ((a : ZMod p)) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hab
    simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, hb] at this
    simpa using this
  have ha' : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (pow_eq_zero_iff two_ne_zero |>.mp ha2)
  obtain ⟨a', rfl⟩ := ha'
  obtain ⟨b', rfl⟩ := hb'
  have h1 : (p : ℤ) * (p * (a' ^ 2 + b' ^ 2)) = p * 1 := by linear_combination hab
  have h2 : (p : ℤ) * (a' ^ 2 + b' ^ 2) = 1 := mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h1
  have h3 : (p : ℤ) ∣ 1 := ⟨_, h2.symm⟩
  have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h3
  have := hp.out.two_le
  omega

theorem a_ne_zero (hab : a ^ 2 + b ^ 2 = p) : (a : ZMod p) ≠ 0 :=
  b_ne_zero (a := b) (b := a) (by linear_combination hab)

/-- `ι = -a/b`, the image of `i` modulo `c = a + bi`. -/
def iota (p : ℕ) (a b : ℤ) : ZMod p := -(a : ZMod p) * (b : ZMod p)⁻¹

theorem iota_sq (hab : a ^ 2 + b ^ 2 = p) : iota p a b * iota p a b = -1 := by
  have hb := b_ne_zero hab
  have h : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hab
    simpa using this
  unfold iota
  field_simp
  linear_combination h

theorem a_add_b_iota (hab : a ^ 2 + b ^ 2 = p) : (a : ZMod p) + b * iota p a b = 0 := by
  have hb := b_ne_zero hab
  unfold iota
  field_simp
  ring

/-- The residue map `ℤ[i] → ZMod p`, `x + yi ↦ x + yι`. -/
def phi (p : ℕ) [Fact p.Prime] (a b : ℤ) (hab : a ^ 2 + b ^ 2 = p) : GaussianInt →+* ZMod p :=
  Zsqrtd.lift ⟨iota p a b, by rw [iota_sq hab]; simp⟩

theorem phi_apply (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    phi p a b hab d = (d.re : ZMod p) + d.im * iota p a b := by
  simp [phi]

theorem phi_I (hab : a ^ 2 + b ^ 2 = p) : phi p a b hab ⟨0, 1⟩ = iota p a b := by
  simp [phi_apply]

theorem phi_intCast (hab : a ^ 2 + b ^ 2 = p) (n : ℤ) : phi p a b hab n = n := map_intCast _ n

theorem phi_surjective (hab : a ^ 2 + b ^ 2 = p) : Function.Surjective (phi p a b hab) := by
  intro t
  refine ⟨((t.val : ℤ) : GaussianInt), ?_⟩
  rw [phi_intCast]
  simp

/-- **The kernel of the residue map is `(c)`.** -/
theorem dvd_iff_phi (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    (⟨a, b⟩ : GaussianInt) ∣ d ↔ phi p a b hab d = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [map_mul, phi_apply]
    simp [a_add_b_iota hab]
  · intro h
    rw [phi_apply] at h
    have hx : (d.re : ZMod p) = -(d.im : ZMod p) * iota p a b := by linear_combination h
    have ha : (a : ZMod p) = -(b : ZMod p) * iota p a b := by linear_combination a_add_b_iota hab
    have hi := iota_sq hab
    have h1 : (p : ℤ) ∣ d.re * a + d.im * b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx, ha]
      linear_combination (d.im : ZMod p) * (b : ZMod p) * hi
    have h2 : (p : ℤ) ∣ d.im * a - d.re * b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx, ha]
      ring
    have hc : (⟨a, b⟩ : GaussianInt) * star ⟨a, b⟩ = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      simp only [Zsqrtd.norm_def]
      exact_mod_cast (show (a * a - -1 * b * b : ℤ) = p by linear_combination hab)
    have hdc : (p : GaussianInt) ∣ d * star ⟨a, b⟩ := by
      have : ((p : ℤ) : GaussianInt) ∣ d * star ⟨a, b⟩ := by
        rw [Zsqrtd.intCast_dvd]
        simp only [Zsqrtd.star_mk, Zsqrtd.re_mul, Zsqrtd.im_mul]
        constructor
        · convert h1 using 1; ring
        · convert h2 using 1; ring
      simpa using this
    rw [← hc] at hdc
    have hne : star (⟨a, b⟩ : GaussianInt) ≠ 0 := by
      intro h0
      have h3 := congrArg Zsqrtd.re h0
      have h4 := congrArg Zsqrtd.im h0
      simp only [Zsqrtd.star_mk] at h3 h4
      have h3' : a = 0 := h3
      have h4' : b = 0 := by have : -b = 0 := h4; omega
      have : (p : ℤ) = 0 := by rw [← hab, h3', h4']; ring
      exact hp.out.ne_zero (by exact_mod_cast this)
    exact (mul_dvd_mul_iff_right hne).mp hdc

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
  · exact hp.out.one_lt.ne' h1
  · exact hp2 h1


theorem p_mod_four (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) : p % 4 = 1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_one_or_self_of_dvd hp.out 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; apply h; exact ⟨k, by omega⟩
    · omega)
  have h4 : ((a : ZMod 4)) ^ 2 + (b : ZMod 4) ^ 2 = ((p : ℤ) : ZMod 4) := by
    have := congrArg (fun x : ℤ => (x : ZMod 4)) hab
    simpa using this
  have key : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h | h
  · exact h
  · exfalso
    apply key (a : ZMod 4) (b : ZMod 4)
    rw [h4]
    have : ((p : ℤ) : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
      push_cast
      rw [ZMod.natCast_mod]
    rw [this, h]
    rfl

/-- **The residue field of a prime of degree one.** -/
theorem isResidueField_phi (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    IsResidueField ⟨a, b⟩ (phi p a b hab) where
  ker := dvd_iff_phi hab
  card := by
    rw [ZMod.card]
    have : (⟨a, b⟩ : GaussianInt).norm = p := by
      simp only [Zsqrtd.norm_def]
      linear_combination hab
    simp [this]
  two := two_ne_zero_zmod hp2

end DegreeOne

section Inert

variable {q : ℕ} [hq : Fact q.Prime]

noncomputable instance instFintypeGaloisField (q n : ℕ) [Fact q.Prime] : Fintype (GaloisField q n) :=
  Fintype.ofFinite _

instance instCharPGaloisField (q n : ℕ) [Fact q.Prime] : CharP (GaloisField q n) q :=
  (Algebra.charP_iff (ZMod q) (GaloisField q n) q).mp inferInstance

theorem card_galoisField_two (q : ℕ) [Fact q.Prime] : Fintype.card (GaloisField q 2) = q ^ 2 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card q 2 two_ne_zero]

theorem ringChar_galoisField (q n : ℕ) [Fact q.Prime] : ringChar (GaloisField q n) = q :=
  ringChar.eq (GaloisField q n) q

theorem isSquare_neg_one_galoisField (hq2 : q ≠ 2) : IsSquare (-1 : GaloisField q 2) := by
  rw [FiniteField.isSquare_iff (by rw [ringChar_galoisField]; exact hq2) (neg_ne_zero.mpr one_ne_zero),
    card_galoisField_two]
  obtain ⟨k, hk⟩ : Odd q := hq.out.odd_of_ne_two hq2
  have : q ^ 2 / 2 = 2 * (k * k + k) := by
    rw [hk]
    ring_nf
    omega
  rw [this, pow_mul]
  simp

/-- A square root of `-1` in `GaloisField q 2`. -/
def iotaQ (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) : GaloisField q 2 :=
  Classical.choose (isSquare_neg_one_galoisField (q := q) hq2)

theorem iotaQ_sq (hq2 : q ≠ 2) : iotaQ q hq2 * iotaQ q hq2 = -1 :=
  (Classical.choose_spec (isSquare_neg_one_galoisField (q := q) hq2)).symm

/-- The residue map `ℤ[i] → GaloisField q 2`, `x + yi ↦ x + yι`. -/
def phiQ (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) : GaussianInt →+* GaloisField q 2 :=
  Zsqrtd.lift ⟨iotaQ q hq2, by rw [iotaQ_sq hq2]; simp⟩

theorem phiQ_apply (hq2 : q ≠ 2) (d : GaussianInt) :
    phiQ q hq2 d = (d.re : GaloisField q 2) + d.im * iotaQ q hq2 := by
  simp [phiQ]

/-- **The residue field of an inert prime.** For a prime `q ≡ 3 (mod 4)`. -/
theorem isResidueField_phiQ (hq3 : q % 4 = 3) :
    IsResidueField (q : GaussianInt) (phiQ q (by omega)) where
  ker := by
    intro d
    have hq2 : q ≠ 2 := by omega
    constructor
    · rintro ⟨e, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
    · intro h
      rw [phiQ_apply] at h
      have hy : ((d.im : ℤ) : GaloisField q 2) = 0 := by
        by_contra hy
        have hι : iotaQ q hq2 = -((d.re : ℤ) : GaloisField q 2) / (d.im : GaloisField q 2) := by
          field_simp
          linear_combination h
        set r : ZMod q := -(d.re : ZMod q) / (d.im : ZMod q)
        have hr : algebraMap (ZMod q) (GaloisField q 2) r = iotaQ q hq2 := by
          rw [hι]; simp [r]
        have hr2 : r * r = -1 := by
          apply (algebraMap (ZMod q) (GaloisField q 2)).injective
          rw [map_mul, hr, iotaQ_sq, map_neg, map_one]
        have : IsSquare (-1 : ZMod q) := ⟨r, hr2.symm⟩
        exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp this hq3
      have hx : ((d.re : ℤ) : GaloisField q 2) = 0 := by rw [hy, zero_mul, add_zero] at h; exact h
      rw [CharP.intCast_eq_zero_iff (GaloisField q 2) q] at hx hy
      have : ((q : ℤ) : GaussianInt) ∣ d := (Zsqrtd.intCast_dvd _ _).mpr ⟨hx, hy⟩
      simpa using this
  card := by
    rw [card_galoisField_two]
    simp [Zsqrtd.norm_def]
    ring_nf
    norm_cast
  two := by
    intro h
    have : ((2 : ℕ) : GaloisField q 2) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (GaloisField q 2) q] at this
    have := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp this
    omega

end Inert

end Reciprocity
