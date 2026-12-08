import ApnRigidity.Targets
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace ApnRigidity

theorem dobbertinExponent_expansion (s : ℕ) (hs : 1 ≤ s) :
    dobbertinExponent s=(s-1)*(s^3+2*s^2+3*s+4)+3 := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, s=t+1 := ⟨s-1,by omega⟩
  have he : (t+1)^4+(t+1)^3+(t+1)^2+(t+1)=
      t*((t+1)^3+2*(t+1)^2+3*(t+1)+4)+4 := by ring
  unfold dobbertinExponent
  rw [he]
  simp only [Nat.add_sub_cancel]
  omega

theorem dobbertinExponent_factor (s : ℕ) (hs : 1 ≤ s) :
    s^5-1=(s-1)*(dobbertinExponent s+2) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, s=t+1 := ⟨s-1,by omega⟩
  have he : (t+1)^5=t*((t+1)^4+(t+1)^3+(t+1)^2+(t+1)+1)+1 := by ring
  have hd : dobbertinExponent (t+1)+2=(t+1)^4+(t+1)^3+(t+1)^2+(t+1)+1 := by
    unfold dobbertinExponent
    omega
  rw [he,hd]
  simp

theorem four_pow_three_dvd (j : ℕ) : 3 ∣ 4^j-1 := by
  have he : ∃ a : ℕ, 4^j=3*a+1 := by
    induction j with
    | zero => exact ⟨0,by norm_num⟩
    | succ j ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨4*a+1,?_⟩
      rw [pow_succ,ha]
      ring
  obtain ⟨a,ha⟩ := he
  exact ⟨a,by omega⟩

theorem four_pow_even (j : ℕ) (hj : j ≠ 0) : 2 ∣ 4^j := by
  cases j with
  | zero => exact (hj rfl).elim
  | succ j =>
    refine ⟨2*4^j,?_⟩
    rw [pow_succ]
    ring

/-- The arithmetic input for the exact power-map multiplicities:
the Dobbertin exponent has gcd exactly three with the order of
the multiplicative group of the quintic field. -/
theorem dobbertinExponent_gcd (j : ℕ) (hj : j ≠ 0) :
    Nat.gcd (dobbertinExponent (4^j)) ((4^j)^5-1)=3 := by
  let s : ℕ := 4^j
  let d := dobbertinExponent s
  let N := s^5-1
  let A := s^3+2*s^2+3*s+4
  let g := Nat.gcd d N
  have hs : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  have he : d=(s-1)*A+3 := dobbertinExponent_expansion s hs
  have hf : N=(s-1)*(d+2) := dobbertinExponent_factor s hs
  have hd : g ∣ d := Nat.gcd_dvd_left d N
  have hN : g ∣ N := Nat.gcd_dvd_right d N
  have htwo : g ∣ 2*(s-1) := by
    have h := Nat.dvd_sub hN (dvd_mul_of_dvd_right hd (s-1))
    have hh : N-(s-1)*d=2*(s-1) := by
      rw [hf,mul_add,mul_comm (s-1) 2]
      omega
    rwa [hh] at h
  have hsix : g ∣ 6 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hd 2)
      (dvd_mul_of_dvd_left htwo A)
    have hh : 2*d-(2*(s-1))*A=6 := by
      rw [he,mul_add,← mul_assoc]
      omega
    rwa [hh] at h
  have h3s : 3 ∣ s-1 := four_pow_three_dvd j
  have h3d : 3 ∣ d := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left h3s A) (dvd_refl 3)
  have h3N : 3 ∣ N := by
    rw [hf]
    exact dvd_mul_of_dvd_left h3s (d+2)
  have h3g : 3 ∣ g := Nat.dvd_gcd h3d h3N
  have hg6 : g ≤ 6 := Nat.le_of_dvd (by decide) hsix
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz] at hsix
    simp at hsix
  have hg : g=3 ∨ g=6 := by omega
  rcases hg with h | h
  · exact h
  · have h2d : 2 ∣ d := by
      rw [h] at hd
      exact dvd_trans (by decide : 2 ∣ 6) hd
    have h2s : 2 ∣ s := four_pow_even j hj
    have h2dp : 2 ∣ d+1 := by
      have hh : d+1=s*(s^3+s^2+s+1) := by
        dsimp [d]
        unfold dobbertinExponent
        have hpos : 1 ≤ s^4+s^3+s^2+s := by omega
        rw [Nat.sub_add_cancel hpos]
        ring
      rw [hh]
      exact dvd_mul_of_dvd_left h2s _
    omega

end ApnRigidity
