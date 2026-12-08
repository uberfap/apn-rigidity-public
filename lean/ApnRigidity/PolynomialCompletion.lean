import ApnRigidity.ExceptionalKernel

open scoped BigOperators Classical

namespace ApnRigidity

section PolynomialCompletion
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_pc : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

theorem quadraticA_cube_sum (x : K) :
    x^3+(x+1)^3=quadraticA x := by
  unfold quadraticA
  linear_combination (x^3+x^2+x)*two_zero_pc (K:=K)

theorem quadraticA_zero_cube (x : K) (hx : quadraticA x=0) :
    x^3=1 := by
  have he : x^3+1=(x+1)*quadraticA x := by
    unfold quadraticA
    linear_combination -(x^2+x)*two_zero_pc (K:=K)
  rw [hx,mul_zero] at he
  linear_combination he-two_zero_pc (K:=K)

theorem quadraticA_zero_card (ω : K) (hω : ω^2+ω+1=0) :
    (Finset.univ.filter (fun x : K => quadraticA x=0)).card=2 := by
  classical
  have he : Finset.univ.filter (fun x : K => quadraticA x=0)=quadraticRoots 1 1 := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_quadraticRoots,one_mul]
    unfold quadraticA
    constructor
    · intro h
      linear_combination h-two_zero_pc (K:=K)
    · intro h
      linear_combination h+two_zero_pc (K:=K)
  rw [he,as_one_card ω hω]

/-- Completing the z fibre adds exactly one Gauss sum at a zero of A
when r=1, and otherwise adds nothing. -/
theorem polynomialP_completed_fibre (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (r x : K) :
    (∑ z : K, if r=x^3+z*quadraticA x then χ (z^2+z) else 0)=
      χ (quadraticA x*(x^3+r)*((x+1)^3+r))+
        (if quadraticA x=0 ∧ r=1 then ∑ z : K, χ (z^2+z) else 0) := by
  classical
  by_cases hx : quadraticA x=0
  · have hc := quadraticA_zero_cube x hx
    by_cases hr : r=1
    · simp [hx,hc,hr,hχ0]
    · simp [hx,hc,hr,hχ0]
  · let z₀ := (r+x^3)/quadraticA x
    have hz : z₀*quadraticA x=r+x^3 := by
      dsimp [z₀]
      field_simp [hx]
    have he : ∀ z : K, r=x^3+z*quadraticA x ↔ z=z₀ := by
      intro z
      constructor
      · intro h
        apply mul_right_cancel₀ hx
        rw [hz]
        linear_combination -h-x^3*two_zero_pc (K:=K)
      · intro h
        rw [h,hz]
        linear_combination -(x^3)*two_zero_pc (K:=K)
    have hsum : (∑ z : K, if r=x^3+z*quadraticA x then χ (z^2+z) else 0)=
        χ (z₀^2+z₀) := by
      simp_rw [he]
      simp
    have h₁ : x^3+r=z₀*quadraticA x := by rw [hz,add_comm r (x^3)]
    have h₂ : (x+1)^3+r=(z₀+1)*quadraticA x := by
      have hh := quadraticA_cube_sum x
      linear_combination hh-hz-x^3*two_zero_pc (K:=K)
    have hp : quadraticA x*(x^3+r)*((x+1)^3+r)=
        (quadraticA x)^3*(z₀^2+z₀) := by
      rw [h₁,h₂]
      ring
    rw [hsum,hp,hmul,hcube _ hx,one_mul]
    simp [hx]

theorem polynomialP_completed_xz (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (ω r : K) (hω : ω^2+ω+1=0) :
    (∑ x : K, ∑ z : K, if r=x^3+z*quadraticA x then χ (z^2+z) else 0)=
      polynomialP χ r+(if r=1 then 2*(∑ z : K, χ (z^2+z)) else 0) := by
  classical
  simp_rw [polynomialP_completed_fibre χ hχ0 hmul hcube r]
  rw [Finset.sum_add_distrib]
  unfold polynomialP
  congr 1
  by_cases hr : r=1
  · simp only [hr,and_true,if_true]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,quadraticA_zero_card ω hω]
    norm_num
  · simp [hr]

/-- The translation X=x+z converts the incidence equation to a depressed
cubic. The algebra is checked over every field of characteristic two. -/
theorem polynomial_incidence_translate (x z : K) :
    x^3+z*quadraticA x=(x+z)^3+(z^2+z)*(x+z+1) := by
  unfold quadraticA
  linear_combination -(x^2*z+2*x*z^2+z^3+z^2)*two_zero_pc (K:=K)

theorem completed_incidence_sum (χ ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (r : K) :
    (∑ x : K, ∑ z : K, if r=x^3+z*quadraticA x then χ (z^2+z) else 0)=
      ∑ B : K, ∑ X : K, if r=X^3+B*(X+1) then (1+ψ B)*χ B else 0 := by
  classical
  rw [Finset.sum_comm]
  have he : (∑ z : K, ∑ x : K, if r=x^3+z*quadraticA x then χ (z^2+z) else 0)=
      ∑ z : K, ∑ X : K, if r=X^3+(z^2+z)*(X+1) then χ (z^2+z) else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    let e : K ≃ K :=
      { toFun := fun x => x+z
        invFun := fun x => x-z
        left_inv := fun x => add_sub_cancel_right x z
        right_inv := fun x => sub_add_cancel x z }
    simp_rw [polynomial_incidence_translate]
    exact Equiv.sum_comp e (fun X => if r=X^3+(z^2+z)*(X+1) then χ (z^2+z) else 0)
  rw [he]
  have hAS := artinSchreier_sum ψ hzero hadd hsquare hψnontrivial
    (fun B => ∑ X : K, if r=X^3+B*(X+1) then χ B else 0)
  rw [← hAS]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hr : r=X^3+B*(X+1) <;> simp [hr]

/-- Exact polynomial completion, including the two exceptional
Gauss-sum fibres. This is the complete equation (8) in §84.3. -/
theorem polynomialP_complete (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω r : K) (hω : ω^2+ω+1=0) :
    polynomialP χ r=
      (∑ B : K, ∑ X : K, if r=X^3+B*(X+1) then (1+ψ B)*χ B else 0)-
      (if r=1 then 2*gaussSumK χ ψ else 0) := by
  classical
  have he := polynomialP_completed_xz χ hχ0 hmul hcube ω r hω
  rw [completed_incidence_sum χ ψ hzero hadd hsquare hψnontrivial r,
    artinSchreier_character_gauss χ ψ hmul hχnontrivial hzero hadd hsquare hψnontrivial] at he
  linear_combination -he

end PolynomialCompletion
end ApnRigidity
