import ApnRigidity.PolynomialKernel

open scoped BigOperators Classical

namespace ApnRigidity

section Boundary
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_bk : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

theorem cubic_character_one (χ : K → ℂ)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) : χ 1=1 := by
  simpa using hcube 1 one_ne_zero

theorem gaussSum_square_character (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) :
    gaussSumK (fun x => (χ x)^2) ψ=gaussSumK χ ψ := by
  classical
  let e : K ≃ K := Equiv.ofBijective (fun x => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  calc
    _ = ∑ x : K, χ (x^2)*ψ (x^2) := by
      unfold gaussSumK
      apply Finset.sum_congr rfl
      intro x _
      change (χ x)^2*ψ x=χ (x^2)*ψ (x^2)
      rw [hsquare,pow_two x,hmul x x,pow_two (χ x)]
    _ = _ := Equiv.sum_comp e (fun x => χ x*ψ x)

theorem artinSchreier_character_gauss (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ x : K, χ (x^2+x))=gaussSumK χ ψ := by
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  rw [← artinSchreier_sum ψ hzero hadd hsquare hψnontrivial χ]
  simp_rw [add_mul,one_mul,mul_comm (ψ _) (χ _)]
  rw [Finset.sum_add_distrib,multiplicative_sum_zero χ hmul c hc hn,zero_add]
  rfl

theorem as_one_card (ω : K) (hω : ω^2+ω+1=0) :
    (quadraticRoots (1 : K) 1).card=2 := by
  have hh : ω^2+1*ω=1 := by
    have h₂ : (2 : K) = 0 := two_zero_bk
    linear_combination hω-h₂
  rw [quadraticRoots_card 1 1 one_ne_zero,if_pos ⟨ω,hh⟩]

/-- Removing the AS values zero and one costs exactly two units of weight
whenever the weight at zero is zero and at one is one. -/
theorem as_restricted_sum (f : K → ℂ) (hf0 : f 0=0) (hf1 : f 1=1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ x ∈ Finset.univ.filter (fun x : K => x^2+x ≠ 0 ∧ x^2+x ≠ 1), f (x^2+x))=
      (∑ x : K, f (x^2+x))-2 := by
  classical
  let S : Finset K := Finset.univ.filter (fun x : K => x^2+x ≠ 1)
  have he :
      (∑ x ∈ Finset.univ.filter (fun x : K => x^2+x ≠ 0 ∧ x^2+x ≠ 1), f (x^2+x))=
        ∑ x ∈ S, f (x^2+x) := by
    apply Finset.sum_subset
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.2⟩
    · intro x hx hnot
      have hx1 := (Finset.mem_filter.mp hx).2
      have hz : x^2+x=0 := by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hx1⟩)
      rw [hz,hf0]
  have hcomp : (Finset.univ.filter (fun x : K => ¬ (x^2+x ≠ 1)))=
      quadraticRoots 1 1 := by
    ext x
    simp [quadraticRoots]
  have hsum : (∑ x ∈ quadraticRoots (1 : K) 1, f (x^2+x))=2 := by
    calc
      _ = ∑ _x ∈ quadraticRoots (1 : K) 1, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := (mem_quadraticRoots 1 1 x).mp hx
        rw [one_mul] at hx'
        rw [hx',hf1]
      _ = _ := by simp [as_one_card ω hω]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset K) (fun x : K => x^2+x ≠ 1) (fun x => f (x^2+x))
  rw [hcomp,hsum] at hpart
  change (∑ x ∈ S, f (x^2+x))+2=∑ x : K, f (x^2+x) at hpart
  rw [he]
  linear_combination hpart

theorem sum_remove_zero_one (f : K → ℂ) :
    (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1), f x)=
      (∑ x : K, f x)-f 0-f 1 := by
  classical
  have he : Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1)=
      ((Finset.univ : Finset K).erase 0).erase 1 := by
    ext x
    simp [and_comm]
  rw [he]
  have h₀ := Finset.sum_erase_add (Finset.univ : Finset K) f (Finset.mem_univ 0)
  have h₁ := Finset.sum_erase_add ((Finset.univ : Finset K).erase 0) f
    (a:=1) (by simp : (1 : K) ∈ (Finset.univ : Finset K).erase 0)
  linear_combination h₀+h₁

theorem quadraticA_character_sum (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ x : K, χ (quadraticA x))=gaussSumK χ ψ := by
  classical
  let e : K ≃ K :=
    { toFun := fun h => h+ω
      invFun := fun x => x-ω
      left_inv := fun h => add_sub_cancel_right h ω
      right_inv := fun x => sub_add_cancel x ω }
  calc
    _ = ∑ h : K, χ (quadraticA (h+ω)) :=
      (Equiv.sum_comp e (fun x => χ (quadraticA x))).symm
    _ = ∑ h : K, χ (h^2+h) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [← artinSchreier_translate_A ω h hω]
    _ = _ := artinSchreier_character_gauss χ ψ hmul hχnontrivial hzero hadd hsquare hψnontrivial

theorem polynomialP_zero (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    polynomialP χ 0=gaussSumK χ ψ-2 := by
  classical
  have hχ1 := cubic_character_one χ hcube
  unfold polynomialP
  have he : (∑ x : K, χ (quadraticA x*(x^3+0)*((x+1)^3+0)))=
      ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1), χ (quadraticA x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ≠ 0 ∧ x ≠ 1
    · rw [if_pos h,add_zero,add_zero,hmul,hmul,hcube x h.1,
        hcube (x+1) (add_one_ne_zero_charTwo h.2),mul_one,mul_one]
    · rw [if_neg h]
      by_cases hx : x=0
      · simp [hx,hχ0]
      · have hx1 : x=1 := by
          by_contra hn
          exact h ⟨hx,hn⟩
        subst x
        simp [add_self_charTwo,hχ0]
  rw [he,sum_remove_zero_one,quadraticA_character_sum χ ψ hmul hχnontrivial
    hzero hadd hsquare hψnontrivial ω hω]
  have hA0 : quadraticA (0 : K)=1 := by simp [quadraticA]
  have hA1 : quadraticA (1 : K)=1 := by simp [quadraticA,add_self_charTwo]
  rw [hA0,hA1,hχ1]
  ring

theorem polynomialP_one_factor (x : K) :
    quadraticA x*(x^3+1)*((x+1)^3+1)=(quadraticA x)^3*(x^2+x) := by
  have h₂ : (2 : K) = 0 := two_zero_bk
  have h₁ : x^3+1=(x+1)*quadraticA x := by
    unfold quadraticA
    linear_combination -(x^2+x)*h₂
  have h₃ : (x+1)^3+1=x*quadraticA x := by
    unfold quadraticA
    linear_combination (x^2+x+1)*h₂
  rw [h₁,h₃]
  ring

theorem polynomialP_one (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    polynomialP χ 1=gaussSumK χ ψ-2 := by
  classical
  have hχ1 := cubic_character_one χ hcube
  unfold polynomialP
  have he : (∑ x : K, χ (quadraticA x*(x^3+1)*((x+1)^3+1)))=
      ∑ x ∈ Finset.univ.filter (fun x : K => x^2+x ≠ 0 ∧ x^2+x ≠ 1), χ (x^2+x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [polynomialP_one_factor]
    by_cases h : x^2+x ≠ 0 ∧ x^2+x ≠ 1
    · have hA : quadraticA x ≠ 0 :=
        add_one_ne_zero_charTwo h.2
      rw [if_pos h,hmul,hcube _ hA,one_mul]
    · rw [if_neg h]
      by_cases hx : x^2+x=0
      · simp [hx,hχ0]
      · have hx1 : x^2+x=1 := by
          by_contra hn
          exact h ⟨hx,hn⟩
        have hA : quadraticA x=0 := by simp [quadraticA,hx1,add_self_charTwo]
        simp [hA,hχ0]
  rw [he,as_restricted_sum χ hχ0 hχ1 ω hω,
    artinSchreier_character_gauss χ ψ hmul hχnontrivial hzero hadd hsquare hψnontrivial]

end Boundary
end ApnRigidity
