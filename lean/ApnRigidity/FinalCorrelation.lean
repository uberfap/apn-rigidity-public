import ApnRigidity.MobiusCompletion
import ApnRigidity.GaussSign

open scoped BigOperators Classical

namespace ApnRigidity

section FinalCorrelation
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Equation (2) of section 84, from the original three-variable
correlation to the original two-variable D sum. All intermediate
expansions and boundary terms are supplied by the preceding lemmas. -/
theorem finalCorrelation_eq_rawD (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    finalCorrelation χ ψ=gaussSumK χ ψ*rawD χ := by
  have h₁ := finalCorrelation_scaled χ ψ hχ0
  have h₂ := expandedC_eq χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare ω hω
  have h₃ := expandedC_split χ ψ hχ0 hmul hcube
  have h₄ := diagonalC_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  have h₅ := offDiagonalC_reduced χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  have h₆ := offReducedC_mobius χ hχ0 hmul hcube hχnontrivial
  have h₇ := mobiusTotal_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  have hG := gaussSum_square_card χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  rw [h₆,h₇] at h₅
  linear_combination h₁-h₂+h₃+h₄+h₅-hG

/-- Complete base-field correlation theorem, in terms of the actual
Gauss sum. No numerical sign or intermediate correlation identity
is taken as a hypothesis. -/
theorem finalCorrelation_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    finalCorrelation χ ψ=(Fintype.card K : ℂ)^2+
      4*(Fintype.card K : ℂ)-4*(Fintype.card K : ℂ)*gaussSumK χ ψ := by
  rw [finalCorrelation_eq_rawD χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω hω,
    rawD_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω]
  have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  linear_combination ((Fintype.card K : ℂ)+4)*hg

/-- The previously declared correlationGoal follows from the actual
base-field cardinality and numerical Gauss-sign identity. -/
theorem correlationGoal_of_gaussSign (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) (j : ℕ)
    (hcard : Fintype.card K=4^j) (hG : gaussSumK χ ψ=gaussSign j) :
    correlationGoal j χ ψ := by
  unfold correlationGoal
  rw [finalCorrelation_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω,
    hG,hcard]
  push_cast
  rw [← pow_mul,Nat.mul_comm j 2]


/-- The numerical base-field correlation theorem follows from the
actual character laws and field order; no Gauss-sign premise remains. -/
theorem correlationGoal_of_character_laws (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) (j : ℕ)
    (hcard : Fintype.card K=4^j) :
    correlationGoal j χ ψ := by
  exact correlationGoal_of_gaussSign χ ψ hχ0 hmul hcube hχnontrivial hzero hadd
    hsquare hψnontrivial ω hω j hcard
      (gaussSum_sign χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
        hψnontrivial j hcard)

end FinalCorrelation
end ApnRigidity
