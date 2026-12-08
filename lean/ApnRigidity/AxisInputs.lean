import ApnRigidity.AxisMoment
import ApnRigidity.PowerFibres

open scoped BigOperators Classical

namespace ApnRigidity

section AxisInputs
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- The arithmetic fibre hypothesis is discharged for the actual
Dobbertin exponent and quintic field order. -/
theorem dobbertinCubeFibres_of_card (j : ℕ) (hj : j ≠ 0)
    (hcard : Fintype.card L=(4^j)^5) :
    dobbertinCubeFibres (4^j) L := by
  classical
  intro y
  exact dobbertin_cube_fibre_card j hj hcard y

theorem dobbertin_zero_of_parameter (j : ℕ) :
    dobbertin (4^j) (0 : L)=0 := by
  unfold dobbertin
  exact zero_pow (dobbertinExponent_ne_zero j)

/-- The standard differential definition of APN, for the actual
map over the extension field. -/
def IsAPNMap (F : L → L) : Prop :=
  ∀ a : L, a ≠ 0 → ∀ b : L,
    (Finset.univ.filter (fun x : L => F (x+a)+F x=b)).card ≤ 2

theorem axisDelta_eq_zero_of_APN (j : ℕ)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L)) (u : L)
    (hu : axisDelta (4^j) u=0) :
    u=0 ∨ u=1 := by
  classical
  let F : L → L := dobbertin (4^j)
  have hF0 : F 0=0 := dobbertin_zero_of_parameter j
  have hF1 : F 1=1 := by simp [F,dobbertin]
  have hdiff : F (u+1)+F u=1 := by
    change 1+F u+F (u+1)=0 at hu
    have h₂ : (2 : L)=0 := by simpa using CharP.cast_eq_zero L 2
    linear_combination hu-h₂
  by_contra hn
  have h0 : u ≠ 0 := fun h => hn (Or.inl h)
  have h1 : u ≠ 1 := fun h => hn (Or.inr h)
  let S : Finset L := Finset.univ.filter (fun x : L => F (x+1)+F x=1)
  have hcard : S.card ≤ 2 := hAPN 1 one_ne_zero 1
  have hsub : ({u,0,1} : Finset L) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdiff⟩
    · simp [S,hF0,hF1]
    · simp [S,add_self_charTwo,hF0,hF1]
  have hthree : ({u,0,1} : Finset L).card=3 := by
    simp [h0,h1,zero_ne_one]
  have hle := Finset.card_le_card hsub
  rw [hthree] at hle
  omega

/-- At the original-axis end only the usual Dobbertin APN theorem
and the character laws remain as inputs to the Walsh moment. The
power-map fibres and zero value are now derived, not assumed. -/
theorem axisWalsh_discrepancy_of_APN (χ ψ : L → ℂ) (j : ℕ) (hj : j ≠ 0)
    (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : L, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (∑ v : L, ((axisWalsh ψ (4^j) v)^3-
        4*(Fintype.card L : ℂ)*axisWalsh ψ (4^j) v))=
      2*(Fintype.card L : ℂ)*gaussSumK χ ψ*
        (axisTrace (4^j) χ-gaussSumK χ ψ) := by
  exact axisWalsh_discrepancy χ ψ (4^j)
    (dobbertinCubeFibres_of_card j hj hcard)
    (dobbertin_zero_of_parameter j)
    (fun u hu => axisDelta_eq_zero_of_APN j hAPN u hu)
    hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω

theorem quintic_gaussSign (j : ℕ) :
    gaussSign (j*5)=(4 : ℂ)^(2*j)*gaussSign j := by
  unfold gaussSign
  have hp : (((-2 : ℂ)^j)^4)=(4 : ℂ)^(2*j) := by
    rw [← pow_mul,Nat.mul_comm j 4,pow_mul,pow_mul (4 : ℂ) 2 j]
    <;> norm_num
  rw [pow_mul (-2 : ℂ) j 5]
  calc
    -(((-2 : ℂ)^j)^5)=(((-2 : ℂ)^j)^4)*(-((-2 : ℂ)^j)) := by ring
    _=_ := by rw [hp]

theorem gaussSum_quintic_sign (χ ψ : L → ℂ) (j : ℕ)
    (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : L, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    gaussSumK χ ψ=(4 : ℂ)^(2*j)*gaussSign j := by
  have hcard' : Fintype.card L=4^(j*5) := by rw [pow_mul,hcard]
  rw [gaussSum_sign χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial (j*5) hcard',quintic_gaussSign]

end AxisInputs
end ApnRigidity
