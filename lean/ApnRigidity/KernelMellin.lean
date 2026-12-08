import ApnRigidity.SignedEvaluation
import ApnRigidity.Targets

open scoped BigOperators Classical

namespace ApnRigidity

section KernelMellin
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem kernelJ_complete (χ : K → ℂ) (hχ0 : χ 0=0) (k : K) :
    kernelJ χ k=∑ x : K, χ (x*(x+1)/(x+k)) := by
  classical
  unfold kernelJ
  apply Finset.sum_congr rfl
  intro x _
  unfold ratioChar
  by_cases h : x+k=0 <;> simp [h,hχ0]

theorem kernelJ_one (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1) :
    kernelJ χ 1= -1 := by
  rw [kernelJ_complete χ hχ0]
  have he : (∑ x : K, χ (x*(x+1)/(x+1)))=completedF χ 1 := by
    unfold completedF
    simp only [one_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [add_comm x 1]
  rw [he,completedF_one χ hχ0 hmul hcube hχnontrivial]

/-- The elementary Mellin value of J at the cubic character. -/
theorem kernelJ_mellin (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ k : K, χ k*kernelJ χ k)= -gaussSumK χ ψ := by
  classical
  simp_rw [kernelJ_complete χ hχ0,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he :
      (∑ x : K, ∑ k : K, χ k*χ (x*(x+1)/(x+k)))=
      ∑ x : K, -χ (x*(x+1)) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x=0
    · simp [hx,hχ0]
    · have hscale : (∑ k : K, χ k*χ (x*(x+1)/(x+k)))=
          ∑ r : K, χ (x*r)*χ (x*(x+1)/(x+x*r)) :=
        (Equiv.sum_comp (scaleEquivGC x hx)
          (fun k : K => χ k*χ (x*(x+1)/(x+k)))).symm
      rw [hscale]
      have hterm : ∀ r : K, χ (x*r)*χ (x*(x+1)/(x+x*r))=
          χ (x*(x+1))*χ (r/(1+r)) := by
        intro r
        by_cases hr : r=1
        · simp [hr,add_self_charTwo,hχ0]
        · have hd : 1+r ≠ 0 := by
            simpa only [add_comm] using add_one_ne_zero_charTwo hr
          rw [← hmul,← hmul]
          congr 1
          have h : x+x*r=x*(1+r) := by ring
          rw [h]
          field_simp [hx,hd] <;> ring
      simp_rw [hterm]
      rw [← Finset.mul_sum,ratio_character_sum χ hχ0 hmul hcube hχnontrivial]
      ring
  rw [he,Finset.sum_neg_distrib]
  have hpoly : (∑ x : K, χ (x*(x+1)))=∑ x : K, χ (x^2+x) := by
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    ring
  rw [hpoly,artinSchreier_character_gauss χ ψ hmul hχnontrivial hzero hadd hsquare
    hψnontrivial]

/-- Completed f(1/k) equals chi(k)*J(k), even at a zero
denominator because both characters are zero there. -/
theorem completedF_inverse (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (k : K) (hk : k ≠ 0) :
    χ k*kernelJ χ k=completedF χ (1/k) := by
  rw [kernelJ_complete χ hχ0]
  unfold completedF
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← hmul]
  congr 1
  have hd : 1+1/k*x=(x+k)/k := by field_simp [hk] <;> ring
  rw [hd]
  by_cases hx : x+k=0
  · simp [hx]
  · field_simp [hx,hk] <;> ring

theorem square_nonzero_sum (f : K → ℂ) :
    (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0), f (x^2))=
      ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0), f x := by
  classical
  apply Finset.sum_bij (fun x _ => x^2)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pow_ne_zero 2 (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy he
    exact eq_of_square_eq_charTwo he
  · intro y hy
    obtain ⟨x,hx⟩ := square_surjective_charTwo y
    have hx0 : x ≠ 0 := by
      intro h
      exact (Finset.mem_filter.mp hy).2 (by simpa [h] using hx.symm)
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx0⟩,hx⟩
  · intros
    rfl

theorem reciprocal_nonzero_sum (f : K → ℂ) :
    (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0), f (1/x))=
      ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0), f x := by
  classical
  apply Finset.sum_bij (fun x _ => 1/x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero one_ne_zero (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy he
    have hh := congrArg (fun z : K => 1/z) he
    simpa only [reciprocal_involution 1 _ (one_ne_zero : (1 : K) ≠ 0)] using hh
  · intro y hy
    exact ⟨1/y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      div_ne_zero one_ne_zero (Finset.mem_filter.mp hy).2⟩,
      reciprocal_involution 1 y one_ne_zero⟩
  · intros
    rfl

theorem nonzero_sum_complete (f : K → ℂ) :
    (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0), f x)=(∑ x : K, f x)-f 0 := by
  classical
  have he : Finset.univ.filter (fun x : K => x ≠ 0)=
      (Finset.univ : Finset K).erase 0 := by ext x; simp
  rw [he]
  have h := Finset.sum_erase_add (Finset.univ : Finset K) f (Finset.mem_univ 0)
  linear_combination h

noncomputable def groupedD (χ : K → ℂ) : ℂ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : K => γ ≠ 0),
    kernelJ χ (γ^2)*kernelF χ γ

/-- Kernel formula at every nonzero frequency, with the single
exceptional correction retained. -/
theorem kernelF_all_nonzero (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω γ : K) (hω : ω^2+ω+1=0) (hγ : γ ≠ 0) :
    kernelF χ γ=χ (γ^2)*(polynomialP χ (1/γ^2)-gaussSumK χ ψ)+
      (if γ=1 then gaussSumK χ ψ else 0) := by
  classical
  by_cases hγ1 : γ=1
  · subst γ
    simp only [one_pow,div_one,if_pos rfl,cubic_character_one χ hcube,one_mul]
    rw [kernelF_one χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω,
      polynomialP_one χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω]
    simp only [if_true]
    ring
  · rw [if_neg hγ1,add_zero]
    exact kernelF_polynomial_reduction χ ψ hχ0 hmul hcube hχnontrivial
      hzero hadd hsquare hψnontrivial ω γ hω hγ hγ1

/-- Equation (7) of §84, starting with the actual grouped kernel sum. -/
theorem groupedD_completed (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    groupedD χ=gaussSumK χ ψ+∑ r : K, completedF χ r*polynomialP χ r := by
  classical
  let G := gaussSumK χ ψ
  let T : Finset K := Finset.univ.filter (fun x : K => x ≠ 0)
  have he : groupedD χ=
      (∑ γ ∈ T, (χ (γ^2)*kernelJ χ (γ^2))*polynomialP χ (1/γ^2))-
      G*(∑ γ ∈ T, χ (γ^2)*kernelJ χ (γ^2))+
      G*kernelJ χ 1 := by
    unfold groupedD
    change (∑ γ ∈ T, kernelJ χ (γ^2)*kernelF χ γ)=_
    have hterm : (∑ γ ∈ T, kernelJ χ (γ^2)*kernelF χ γ)=
        ∑ γ ∈ T, ((χ (γ^2)*kernelJ χ (γ^2))*polynomialP χ (1/γ^2)-
          G*(χ (γ^2)*kernelJ χ (γ^2))+
          (if γ=1 then G*kernelJ χ 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro γ hγm
      have hγ := (Finset.mem_filter.mp hγm).2
      rw [kernelF_all_nonzero χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
        hψnontrivial ω γ hω hγ]
      by_cases hγ1 : γ=1
      · subst γ
        simp only [one_pow,if_pos rfl]
        dsimp [G]
        ring
      · rw [if_neg hγ1,if_neg hγ1,add_zero,add_zero]
        dsimp [G]
        ring
    rw [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [T]
  rw [he]
  have hM : (∑ γ ∈ T, χ (γ^2)*kernelJ χ (γ^2))= -G := by
    change (∑ γ ∈ Finset.univ.filter (fun γ : K => γ ≠ 0),
      (fun k => χ k*kernelJ χ k) (γ^2))=_
    rw [square_nonzero_sum (fun k : K => χ k*kernelJ χ k),nonzero_sum_complete,
      kernelJ_mellin χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial]
    simp [hχ0,G]
  have hP : (∑ γ ∈ T, (χ (γ^2)*kernelJ χ (γ^2))*polynomialP χ (1/γ^2))=
      ∑ r ∈ T, completedF χ r*polynomialP χ r := by
    change (∑ γ ∈ Finset.univ.filter (fun γ : K => γ ≠ 0),
      (fun k => (χ k*kernelJ χ k)*polynomialP χ (1/k)) (γ^2))=_
    rw [square_nonzero_sum (fun k : K => (χ k*kernelJ χ k)*polynomialP χ (1/k))]
    calc
      _ = ∑ k ∈ T, (fun r => completedF χ r*polynomialP χ r) (1/k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [completedF_inverse χ hχ0 hmul k (Finset.mem_filter.mp hk).2]
      _ = _ := reciprocal_nonzero_sum (fun r : K => completedF χ r*polynomialP χ r)
  rw [hM,hP,kernelJ_one χ hχ0 hmul hcube hχnontrivial]
  change (∑ r ∈ Finset.univ.filter (fun r : K => r ≠ 0),
    completedF χ r*polynomialP χ r)-G*(-G)+G*(-1)=_
  rw [nonzero_sum_complete,
    completedF_zero χ ψ hmul hχnontrivial hzero hadd hsquare hψnontrivial,
    polynomialP_zero χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω]
  dsimp [G]
  ring

theorem groupedD_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    groupedD χ=(Fintype.card K : ℂ)*gaussSumK χ ψ+
      4*gaussSumK χ ψ-4*(Fintype.card K : ℂ) := by
  rw [groupedD_completed χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω hω,
    completed_correlation_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω hω]

end KernelMellin
end ApnRigidity
