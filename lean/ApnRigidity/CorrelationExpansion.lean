import ApnRigidity.OriginalD
import ApnRigidity.ASFourier

open scoped BigOperators Classical

namespace ApnRigidity

section CorrelationExpansion
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def puncturedK : Finset K :=
  Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1)

noncomputable def nonzeroK : Finset K :=
  Finset.univ.filter (fun x : K => x ≠ 0)

theorem character_four_eq (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) (x : K) :
    (χ x)^4=χ x := by
  by_cases hx : x=0
  · simp [hx,hχ0]
  · linear_combination χ x*character_value_cube χ hmul hcube x hx

theorem kernelJ_translate (χ : K → ℂ) (hχ0 : χ 0=0) (k : K) :
    kernelJ χ (k+1)=kernelJ χ k := by
  classical
  rw [kernelJ_complete χ hχ0,kernelJ_complete χ hχ0]
  calc
    _ = ∑ x : K, χ ((x+1)*(x+1+1)/(x+1+(k+1))) :=
      (Equiv.sum_comp (translationEquivOC 1)
        (fun x : K => χ (x*(x+1)/(x+(k+1))))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      have h : x+1+(k+1)=x+k := by
        calc
          _ = x+k+(1+1) := by ring
          _ = _ := by rw [add_self_charTwo,add_zero]
      rw [h,add_assoc x 1 1,add_self_charTwo,add_zero,mul_comm (x+1) x]

theorem kernelJ_zero (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1) :
    kernelJ χ 0= -1 := by
  have h := kernelJ_translate χ hχ0 (0 : K)
  rw [zero_add,kernelJ_one χ hχ0 hmul hcube hχnontrivial] at h
  exact h.symm

/-- The expanded J kernel agrees with the scaled original kernel except
at the single point u=v=1, where the diagonal adds the field cardinality. -/
theorem J_expansion (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (u v : K) :
    (∑ r : K, χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2)=
      kernelJ χ ((1+u)*(1+v))+
        (if u=1 ∧ v=1 then (Fintype.card K : ℂ) else 0) := by
  classical
  by_cases hv : v=1
  · subst v
    have hχ1 := cubic_character_one χ hcube
    have he : (∑ r : K, χ r*χ ((1+(1 : K))*r+1)*(χ (r+u+1))^2)=
        ∑ r : K, χ r*(χ (r+(u+1)))^2 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [add_self_charTwo,zero_mul,zero_add,hχ1,mul_one,add_assoc]
    rw [he,ordinary_ratio_sum χ hχ0 hmul hcube hχnontrivial,
      add_self_charTwo,mul_zero,kernelJ_zero χ hχ0 hmul hcube hχnontrivial]
    by_cases hu : u=1
    · simp [hu,add_self_charTwo]
      ring
    · simp [hu,add_one_ne_zero_charTwo hu]
  · have hd : 1+v ≠ 0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv
    rw [if_neg (fun h => hv h.2),add_zero,kernelJ_complete χ hχ0]
    symm
    calc
      _ = ∑ r : K, χ (((1+v)*r*((1+v)*r+1))/
          ((1+v)*r+(1+u)*(1+v))) :=
        (Equiv.sum_comp (scaleEquivGC (1+v) hd)
          (fun x : K => χ (x*(x+1)/(x+(1+u)*(1+v))))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        have h : (1+v)*r+(1+u)*(1+v)=(1+v)*(r+u+1) := by ring
        rw [h]
        by_cases hr : r+u+1=0
        · simp [hr,hχ0]
        · have hf : ((1+v)*r*((1+v)*r+1))/((1+v)*(r+u+1))=
              (r*((1+v)*r+1))/(r+u+1) := by
            field_simp [hd,hr] <;> ring
          rw [hf,cubic_character_div χ hχ0 hmul hcube,hmul r ((1+v)*r+1)]

theorem phiKernel_add_p (w : K) (hw : w ≠ 1) :
    phiKernel w=w+pKernel w := by
  have hd : 1+w ≠ 0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hw
  unfold phiKernel pKernel
  have h : (1+w)^2=1+w^2 := by rw [square_add_charTwo,one_pow]
  rw [h]
  have hd' : 1+w^2 ≠ 0 := h ▸ pow_ne_zero 2 hd
  field_simp [hd']
  have h₂ : (2 : K)=0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination -w*h₂

theorem phiKernel_mul_p (w : K) :
    phiKernel w=w^2*pKernel w := by
  unfold phiKernel pKernel
  ring

theorem reciprocal_scaled_nonzero_sum (f : K → ℂ) (u : K) (hu : u ≠ 0) :
    (∑ d ∈ (nonzeroK : Finset K), f d)=
      ∑ v ∈ (nonzeroK : Finset K), f (u/v) := by
  classical
  symm
  apply Finset.sum_bij (fun v _ => u/v)
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero hu (Finset.mem_filter.mp hv).2⟩
  · intro v hv v' hv' h
    have hh := congrArg (fun z : K => u/z) h
    simpa only [reciprocal_involution u _ hu] using hh
  · intro d hd
    exact ⟨u/d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      div_ne_zero hu (Finset.mem_filter.mp hd).2⟩,reciprocal_involution u d hu⟩
  · intros
    rfl

noncomputable def scaledC (χ ψ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ u : K, ∑ v ∈ (nonzeroK : Finset K),
    χ w*(χ u)^2*kernelJ χ ((1+u)*(1+v))*
      ψ ((pKernel w+phiKernel w/v)*u)

/-- The actual finalCorrelation, with the original excluded terms,
is reindexed by d=u/v. The u=0 slice is identically zero. -/
theorem finalCorrelation_scaled (χ ψ : K → ℂ) (hχ0 : χ 0=0) :
    finalCorrelation χ ψ=scaledC χ ψ := by
  classical
  unfold finalCorrelation scaledC puncturedK
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ≠ 0 ∧ w ≠ 1
  · rw [if_pos hw]
    simp only [hw.1,hw.2,false_or]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u=0
    · simp [hu,hχ0]
    · have he :
          (∑ d : K, if d=0 then 0 else
            χ w*(χ u)^2*kernelJ χ (u+(u^2+u)/d)*ψ (pKernel w*u+phiKernel w*d))=
          ∑ d ∈ (nonzeroK : Finset K),
            χ w*(χ u)^2*kernelJ χ (u+(u^2+u)/d)*ψ (pKernel w*u+phiKernel w*d) := by
        unfold nonzeroK
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d=0 <;> simp [hd]
      rw [he,reciprocal_scaled_nonzero_sum (fun d : K =>
        χ w*(χ u)^2*kernelJ χ (u+(u^2+u)/d)*ψ (pKernel w*u+phiKernel w*d)) u hu]
      apply Finset.sum_congr rfl
      intro v hv
      have hv0 := (Finset.mem_filter.mp hv).2
      have harg : u+(u^2+u)/(u/v)+1=(1+u)*(1+v) := by
        field_simp [hu,hv0] <;> ring
      rw [← harg,kernelJ_translate χ hχ0]
      have hp : pKernel w*u+phiKernel w*(u/v)=(pKernel w+phiKernel w/v)*u := by ring
      rw [hp]
  · rw [if_neg hw]
    have h : w=0 ∨ w=1 := by
      by_cases hw0 : w=0
      · exact Or.inl hw0
      · exact Or.inr (by by_contra hn; exact hw ⟨hw0,hn⟩)
    rcases h with rfl | rfl <;> simp

noncomputable def expandedC (χ ψ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ u : K, ∑ v ∈ (nonzeroK : Finset K), ∑ r : K,
    χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
      ψ ((pKernel w+phiKernel w/v)*u)

theorem punctured_gauss (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (ω : K) (hω : ω^2+ω+1=0) :
    (∑ w ∈ (puncturedK : Finset K), χ w*ψ w)=gaussSumK χ ψ-1 := by
  unfold puncturedK
  rw [sum_remove_zero_one]
  simp [gaussSumK,hχ0,hzero,cubic_character_one χ hcube,
    additive_character_one ψ hzero hadd hsquare ω hω]

/-- The unique overcount from J expansion is s(G-1). -/
theorem expandedC_eq (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (ω : K) (hω : ω^2+ω+1=0) :
    expandedC χ ψ=scaledC χ ψ+
      (Fintype.card K : ℂ)*(gaussSumK χ ψ-1) := by
  classical
  unfold expandedC scaledC
  have he :
      (∑ w ∈ (puncturedK : Finset K), ∑ u : K, ∑ v ∈ (nonzeroK : Finset K), ∑ r : K,
        χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
          ψ ((pKernel w+phiKernel w/v)*u))=
      ∑ w ∈ (puncturedK : Finset K), ∑ u : K, ∑ v ∈ (nonzeroK : Finset K),
        (χ w*(χ u)^2*kernelJ χ ((1+u)*(1+v))*
          ψ ((pKernel w+phiKernel w/v)*u)+
        (if u=1 ∧ v=1 then (Fintype.card K : ℂ)*χ w*ψ w else 0)) := by
    apply Finset.sum_congr rfl
    intro w hw
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hf :
        (∑ r : K, χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
          ψ ((pKernel w+phiKernel w/v)*u))=
        (χ w*(χ u)^2*ψ ((pKernel w+phiKernel w/v)*u))*
          (∑ r : K, χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hf,J_expansion χ hχ0 hmul hcube hχnontrivial]
    by_cases h : u=1 ∧ v=1
    · obtain ⟨rfl,rfl⟩ := h
      have hw1 := (Finset.mem_filter.mp hw).2.2
      have hp : pKernel w+phiKernel w=w := by
        rw [phiKernel_add_p w hw1,add_comm (pKernel w) (w+pKernel w),add_assoc,add_self_charTwo,add_zero]
      simp only [and_self,if_true,div_one,mul_one,hp,cubic_character_one χ hcube,one_pow]
      ring
    · rw [if_neg h,if_neg h,add_zero,add_zero]
      ring
  rw [he]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  have hterm : ∀ w : K,
      (∑ u : K, ∑ v ∈ (nonzeroK : Finset K),
        if u=1 ∧ v=1 then (Fintype.card K : ℂ)*χ w*ψ w else 0)=
        (Fintype.card K : ℂ)*χ w*ψ w := by
    intro w
    have hs : ∀ u : K, (∑ v ∈ (nonzeroK : Finset K),
        if u=1 ∧ v=1 then (Fintype.card K : ℂ)*χ w*ψ w else 0)=
        if u=1 then (Fintype.card K : ℂ)*χ w*ψ w else 0 := by
      intro u
      by_cases hu : u=1
      · subst u
        simp [nonzeroK]
      · simp [hu]
    simp_rw [hs]
    simp
  simp_rw [hterm]
  have hfactor :
      (∑ w ∈ (puncturedK : Finset K), (Fintype.card K : ℂ)*χ w*ψ w)=
        (Fintype.card K : ℂ)*(∑ w ∈ (puncturedK : Finset K), χ w*ψ w) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hfactor,punctured_gauss χ ψ hχ0 hmul hcube hzero hadd hsquare ω hω]

end CorrelationExpansion
end ApnRigidity
