import ApnRigidity.PolynomialCompletion
import ApnRigidity.OrdinaryCorrelation
import ApnRigidity.SignedRatio

open scoped BigOperators Classical

namespace ApnRigidity

section CorrelationAssembly
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- The completed ratio-character kernel in §84(7).
Division by zero has zero weight because chi(0)=0. -/
noncomputable def completedF (χ : K → ℂ) (r : K) : ℂ :=
  ∑ y : K, χ (y*(y+1)/(1+r*y))

noncomputable def signedU (χ ψ : K → ℂ) : ℂ :=
  ∑ x : K, ∑ y : K, ∑ B : K,
    χ B*χ (y*(y+1))*(χ (1+y*x^3+y*B*(x+1)))^2*ψ B

theorem completedF_zero (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    completedF χ 0=gaussSumK χ ψ := by
  unfold completedF
  simp only [zero_mul,add_zero,div_one]
  have he : (∑ y : K, χ (y*(y+1)))=∑ y : K, χ (y^2+y) := by
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    ring
  rw [he,artinSchreier_character_gauss χ ψ hmul hχnontrivial
    hzero hadd hsquare hψnontrivial]

theorem completedF_one (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1) :
    completedF χ 1= -1 := by
  classical
  have hχ1 := cubic_character_one χ hcube
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have he : completedF χ 1=∑ y : K, (χ y-(if y=1 then 1 else 0)) := by
    unfold completedF
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y=1
    · simp [hy,add_self_charTwo,hχ0,hχ1]
    · have hd : 1+y ≠ 0 := by
        simpa only [add_comm] using add_one_ne_zero_charTwo hy
      have hh : y*(y+1)/(1+1*y)=y := by
        rw [one_mul,add_comm y 1]
        field_simp [hd]
      rw [hh,if_neg hy,sub_zero]
  rw [he,Finset.sum_sub_distrib,multiplicative_sum_zero χ hmul c hc hn]
  simp

/-- Finite incidence reindexing after multiplication by an arbitrary
test function. The exceptional correction is retained exactly. -/
theorem weighted_polynomial_completion (χ ψ f : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ r : K, f r*polynomialP χ r)=
      (∑ B : K, ∑ X : K, f (X^3+B*(X+1))*((1+ψ B)*χ B))-
        f 1*(2*gaussSumK χ ψ) := by
  classical
  have he : ∀ r : K, polynomialP χ r=
      (∑ B : K, ∑ X : K, if r=X^3+B*(X+1) then (1+ψ B)*χ B else 0)-
      (if r=1 then 2*gaussSumK χ ψ else 0) :=
    fun r => polynomialP_complete χ ψ hχ0 hmul hcube hχnontrivial hzero hadd
      hsquare hψnontrivial ω r hω
  simp_rw [he,mul_sub]
  rw [Finset.sum_sub_distrib]
  have hmain :
      (∑ r : K, f r*(∑ B : K, ∑ X : K,
        if r=X^3+B*(X+1) then (1+ψ B)*χ B else 0))=
      ∑ B : K, ∑ X : K, f (X^3+B*(X+1))*((1+ψ B)*χ B) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    simp_rw [mul_ite,mul_zero]
    simp
  have hboundary :
      (∑ r : K, f r*(if r=1 then 2*gaussSumK χ ψ else 0))=
        f 1*(2*gaussSumK χ ψ) := by
    simp_rw [mul_ite,mul_zero]
    simp
  rw [hmain,hboundary]

/-- The completed polynomial correlation splits into the actual
unrestricted ordinary and signed triple sums, with no remaining
incidence indicator. -/
theorem completedF_incidence (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) :
    (∑ B : K, ∑ X : K, completedF χ (X^3+B*(X+1))*((1+ψ B)*χ B))=
      ordinaryU χ+signedU χ ψ := by
  classical
  calc
    _ = ∑ X : K, ∑ y : K, ∑ B : K,
        (χ B*χ (y*(y+1))*(χ (1+y*X^3+y*B*(X+1)))^2+
        χ B*χ (y*(y+1))*(χ (1+y*X^3+y*B*(X+1)))^2*ψ B) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      simp_rw [completedF,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro B _
      have hp : 1+(X^3+B*(X+1))*y=1+y*X^3+y*B*(X+1) := by ring
      rw [cubic_character_div χ hχ0 hmul hcube,hp]
      ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rfl

/-- Exact §84(9) assembly for the completed expression in §84(7).
The equality between this expression and the earlier D kernel
is a separate reindexing theorem. -/
theorem completed_correlation_assembly (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    gaussSumK χ ψ+(∑ r : K, completedF χ r*polynomialP χ r)=
      3*gaussSumK χ ψ+ordinaryU χ+signedU χ ψ := by
  rw [weighted_polynomial_completion χ ψ (completedF χ) hχ0 hmul hcube
    hχnontrivial hzero hadd hsquare hψnontrivial ω hω,
    completedF_one χ hχ0 hmul hcube hχnontrivial,
    completedF_incidence χ ψ hχ0 hmul hcube]
  ring

end CorrelationAssembly
end ApnRigidity
