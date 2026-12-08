import ApnRigidity.GoldCompletion

open scoped BigOperators Classical

namespace ApnRigidity

section VBridge
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- At x=1 the reciprocal substitution is still bijective on the
nonzero domain. Thus the Kloosterman completion retains the diagonal. -/
theorem V_inner_one (ψ : K → ℂ) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (v : K) (hv : v ≠ 0) :
    (∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
      ψ (1+a*(1+1)+1^3/(a*v)))=ψ 1*ordinaryKl ψ 0 := by
  classical
  unfold ordinaryKl
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun a _ => 1/(a*v))
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero one_ne_zero
      (mul_ne_zero (Finset.mem_filter.mp ha).2 hv)⟩
  · intro a ha b hb he
    have ha0 := (Finset.mem_filter.mp ha).2
    have hb0 := (Finset.mem_filter.mp hb).2
    have h := (div_eq_div_iff (mul_ne_zero ha0 hv) (mul_ne_zero hb0 hv)).mp he
    simp only [one_mul] at h
    exact mul_right_cancel₀ hv h.symm
  · intro u hu
    have hu0 := (Finset.mem_filter.mp hu).2
    refine ⟨1/(u*v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      div_ne_zero one_ne_zero (mul_ne_zero hu0 hv)⟩,?_⟩
    field_simp [hu0,hv] <;> ring
  · intro a ha
    simp only [add_self_charTwo,mul_zero,add_zero,one_pow,zero_div,hadd]

/-- At x different from 1 the scaling u=a*(x+1) is bijective on the
punctured field, including the x=0 case without any separate correction. -/
theorem V_inner_other (ψ : K → ℂ) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (x v : K) (hx : x ≠ 1) (hv : v ≠ 0) :
    (∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
      ψ (x+a*(x+1)+x^3/(a*v)))=
        ψ x*ordinaryKl ψ (x^3*(x+1)/v) := by
  classical
  have ht := add_one_ne_zero_charTwo hx
  unfold ordinaryKl
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun a _ => a*(x+1))
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mul_ne_zero (Finset.mem_filter.mp ha).2 ht⟩
  · intro a ha b hb he
    exact mul_right_cancel₀ ht he
  · intro u hu
    refine ⟨u/(x+1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      div_ne_zero (Finset.mem_filter.mp hu).2 ht⟩,?_⟩
    exact div_mul_cancel₀ u ht
  · intro a ha
    have ha0 := (Finset.mem_filter.mp ha).2
    have he : x^3/(a*v)=(x^3*(x+1)/v)/(a*(x+1)) := by
      field_simp [ha0,hv,ht] <;> ring
    rw [add_assoc,hadd,he]

/-- Equation (13), with the original three variables and exact
nonzero domains for a and v. -/
noncomputable def completedVRaw (χ ψ : K → ℂ) : ℂ :=
  ∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0),
    ∑ x : K, ∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
      (χ (v*(v+1)))^2*ψ (x+a*(x+1)+x^3/(a*v))

theorem completedVRaw_eq (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    completedVRaw χ ψ=completedV χ ψ := by
  classical
  unfold completedVRaw completedV
  have he :
      (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0),
        (χ (v*(v+1)))^2*completedH ψ v)=
      ∑ v : K, (χ (v*(v+1)))^2*completedH ψ v := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v _ hv
    have hv0 : v=0 := by simpa using hv
    simp [hv0,hχ0]
  rw [← he]
  apply Finset.sum_congr rfl
  intro v hv
  have hv0 := (Finset.mem_filter.mp hv).2
  unfold completedH
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  congr 1
  by_cases hx : x=1
  · subst x
    have h₂ : (1 : K)+1=0 := add_self_charTwo 1
    rw [h₂,mul_zero,zero_div]
    simpa only [add_self_charTwo] using V_inner_one ψ hadd v hv0
  · exact V_inner_other ψ hadd x v hx hv0

end VBridge
end ApnRigidity
