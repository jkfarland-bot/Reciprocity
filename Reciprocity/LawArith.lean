module

public import Mathlib

@[expose] public section

/-!
# The exponent arithmetic of the quartic reciprocity law
-/

namespace Reciprocity

theorem two_mul_mul_mod (Q Q' : ℤ) : (2 * Q * Q') % 4 = (2 * ((Q % 2) * (Q' % 2))) % 4 := by
  have h : (Q * Q') % 2 = ((Q % 2) * (Q' % 2)) % 2 := Int.mul_emod _ _ _
  rw [show 2 * Q * Q' = 2 * (Q * Q') by ring]
  omega

theorem primary_Q_parity (a b Q : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hpa : (a + b) % 4 = 1)
    (hQ : 4 * Q = a ^ 2 + b ^ 2 - 1) : Q % 2 = if a % 4 = 1 then 0 else 1 := by
  obtain ⟨u, r, hr0, hr4, rfl⟩ : ∃ u r, 0 ≤ r ∧ r < 4 ∧ a = 4 * u + r :=
    ⟨a / 4, a % 4, by omega, by omega, by omega⟩
  obtain ⟨w, t, ht0, ht4, rfl⟩ : ∃ w t, 0 ≤ t ∧ t < 4 ∧ b = 4 * w + t :=
    ⟨b / 4, b % 4, by omega, by omega, by omega⟩
  have e : 4 * Q = 16 * (u * u) + 8 * u * r + r * r + (16 * (w * w) + 8 * w * t + t * t) - 1 := by
    rw [hQ]; ring
  clear hQ
  interval_cases r <;> interval_cases t <;> omega

theorem primary_bd_mod (a b c d : ℤ) (hb : b % 2 = 0) (hd : d % 2 = 0) (hpa : (a + b) % 4 = 1)
    (hpc : (c + d) % 4 = 1) : (b * d) % 8 = if a % 4 = 3 ∧ c % 4 = 3 then 4 else 0 := by
  obtain ⟨w, s, hs0, hs4, rfl⟩ : ∃ w s, 0 ≤ s ∧ s < 4 ∧ b = 4 * w + s :=
    ⟨b / 4, b % 4, by omega, by omega, by omega⟩
  obtain ⟨v, t, ht0, ht4, rfl⟩ : ∃ v t, 0 ≤ t ∧ t < 4 ∧ d = 4 * v + t :=
    ⟨d / 4, d % 4, by omega, by omega, by omega⟩
  have e : (4 * w + s) * (4 * v + t) = 16 * (w * v) + 4 * w * t + 4 * v * s + s * t := by ring
  rw [e]
  interval_cases s <;> interval_cases t <;> omega

set_option maxHeartbeats 2000000 in
theorem law_arith (a b c d Q Q' Ka Kc : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1)
    (hd : d % 2 = 0) (hpa : (a + b) % 4 = 1) (hpc : (c + d) % 4 = 1)
    (hQ : 4 * Q = a ^ 2 + b ^ 2 - 1) (hQ' : 4 * Q' = c ^ 2 + d ^ 2 - 1)
    (hKa1 : a % 4 = 1 → Ka = 2 * ((a - 1) / 4)) (hKa3 : a % 4 = 3 → Ka = 2 * Q + 2 * ((-a - 1) / 4))
    (hKc1 : c % 4 = 1 → Kc = 2 * ((c - 1) / 4)) (hKc3 : c % 4 = 3 → Kc = 2 * Q' + 2 * ((-c - 1) / 4))
    (m : ℤ) (hm : m = a * c + b * d) :
    ((if m % 4 = 1 then 0 else 2 * Q - 2 * Q') +
      2 * (((if m % 4 = 1 then m else -m) - 1) / 4) + (Kc - Ka)) % 4 = (2 * Q * Q') % 4 := by
  rw [two_mul_mul_mod]
  have h1 := primary_Q_parity a b Q ha hb hpa hQ
  have h2 := primary_Q_parity c d Q' hc hd hpc hQ'
  have h1' : Q % 2 = (a % 4) / 2 := by rw [h1]; split_ifs <;> omega
  have h2' : Q' % 2 = (c % 4) / 2 := by rw [h2]; split_ifs <;> omega
  have hKa : Ka % 4 = 2 * ((a % 8) / 4) := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
    · rw [hKa1 h]; omega
    · rw [hKa3 h]; omega
  have hKc : Kc % 4 = 2 * ((c % 8) / 4) := by
    rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with h | h
    · rw [hKc1 h]; omega
    · rw [hKc3 h]; omega
  have h3 := primary_bd_mod a b c d hb hd hpa hpc
  have h4 : (a * c) % 8 = ((a % 8) * (c % 8)) % 8 := Int.mul_emod _ _ _
  have hm8 : m % 8 = ((a * c) % 8 + (b * d) % 8) % 8 := by rw [hm]; omega
  generalize a * c = ac at h4 hm8
  generalize b * d = bd at h3 hm8
  clear hm hQ hQ' h1 h2 hKa1 hKa3 hKc1 hKc3
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hc8 : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
  rcases ha8 with ha8 | ha8 | ha8 | ha8 <;> rcases hc8 with hc8 | hc8 | hc8 | hc8 <;>
    rw [ha8, hc8] at h4 <;> norm_num at h4 <;>
    split_ifs at h3 with hh <;>
    rcases Int.emod_two_eq_zero_or_one Q with hq | hq <;>
    rcases Int.emod_two_eq_zero_or_one Q' with hq' | hq' <;> rw [hq, hq'] <;> split_ifs <;>
    omega

end Reciprocity
