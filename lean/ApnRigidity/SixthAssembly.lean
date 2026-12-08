import ApnRigidity.SixthCompletion
import ApnRigidity.SixthMomentBridge
import ApnRigidity.FourthMoment
import ApnRigidity.FinalCorrelation
import ApnRigidity.ActualSection81

open scoped BigOperators Classical

namespace ApnRigidity

section SixthAssembly
variable {K I : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype I]

theorem sixthMomentFiber_one_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    sixthMomentFiber χ 1=3*gaussSumK χ ψ-(Fintype.card K : ℂ)-2 := by
  rw [sixthMomentFiber_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn 1 one_ne_zero,
    sixthG_one_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    add_self_charTwo,hχ0]
  ring

theorem sixthMomentFiber_total (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ k ∈ (nonzeroK : Finset K), sixthMomentFiber χ k)=
      2*(gaussSumK χ ψ-1)*((Fintype.card K : ℂ)-1)+
      3*(Fintype.card K : ℂ)*(1-gaussSumK χ ψ)+
      gaussSumK χ ψ*(1-gaussSumK χ ψ)*(gaussSumK χ ψ-2) := by
  classical
  let S : Finset K := nonzeroK
  let s : ℂ := Fintype.card K
  let g := gaussSumK χ ψ
  have he : (∑ k ∈ S, sixthMomentFiber χ k)=
      (∑ k ∈ S, (2*(g-1):ℂ))+
      3*s*(∑ k ∈ S, χ (1+k)*kernelJ χ k)+
      (∑ k ∈ S, sixthG χ ψ k) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [sixthMomentFiber_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn k
      (Finset.mem_filter.mp hk).2]
    ring
  change (∑ k ∈ S, sixthMomentFiber χ k)=_
  rw [he,fourthKernel_nonzero_sum χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    sixthG_total_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω]
  unfold S nonzeroK
  rw [nonzero_sum_complete (fun _ : K => (2*(g-1):ℂ))]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change s*(2*(g-1))-2*(g-1)+3*s*(1-g)+g*(1-g)*(g-2)=_
  ring

theorem kernelJ_punctured_mobius_total (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    (∑ k ∈ (puncturedK : Finset K), kernelJ χ (k/(1+k)))=2 := by
  rw [punctured_mobius_sum (kernelJ χ)]
  unfold puncturedK
  rw [sum_remove_zero_one,kernelJ_total_zero χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    kernelJ_zero χ hχ0 hmul hcube hn,kernelJ_one χ hχ0 hmul hcube hn]
  ring

theorem sixthMomentFiber_weighted (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ k ∈ (puncturedK : Finset K), kernelJ χ (k/(1+k))*sixthMomentFiber χ k)=
      4*(gaussSumK χ ψ-1)+3*(Fintype.card K : ℂ)*
        (2*gaussSumK χ ψ-(Fintype.card K : ℂ)-1)+
      gaussSumK χ ψ*sixthRawCorrelation χ ψ := by
  classical
  let P : Finset K := puncturedK
  let s : ℂ := Fintype.card K
  let g := gaussSumK χ ψ
  have he : (∑ k ∈ P, kernelJ χ (k/(1+k))*sixthMomentFiber χ k)=
      2*(g-1)*(∑ k ∈ P, kernelJ χ (k/(1+k)))+3*s*fourthJoint χ+
        (∑ k ∈ P, kernelJ χ (k/(1+k))*sixthG χ ψ k) := by
    unfold fourthJoint
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [sixthMomentFiber_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn k
      (Finset.mem_filter.mp hk).2.1]
    ring
  rw [he,kernelJ_punctured_mobius_total χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    fourthJoint_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    sixthG_weighted_kernel χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω]
  ring

/-- Corrected split multiplier against an arbitrary sixth kernel.
The value at k=1 is 1-s, not s+1. -/
theorem correctedMultiplier_sixth_kernel (χ F : K → ℂ) :
    (∑ k ∈ (nonzeroK : Finset K), correctedMultiplierKernel χ (1/k)*F k)=
      ((Fintype.card K : ℂ)+1)*(∑ k ∈ (nonzeroK : Finset K), F k)-
      2*(Fintype.card K : ℂ)*F 1+
      (∑ k ∈ (puncturedK : Finset K), kernelJ χ (k/(1+k))*F k) := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  let s : ℂ := Fintype.card K
  have hP : S.erase 1=P := by
    ext k
    simp [S,P,nonzeroK,puncturedK,and_comm]
  have h1 : (1 : K)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero⟩
  let B : K → ℂ := fun k => correctedMultiplierKernel χ (1/k)*F k
  have hb : (∑ k ∈ S, B k)=(∑ k ∈ P, B k)+B 1 := by
    rw [← hP]
    exact (Finset.sum_erase_add S B h1).symm
  have hf : (∑ k ∈ S, F k)=(∑ k ∈ P, F k)+F 1 := by
    rw [← hP]
    exact (Finset.sum_erase_add S F h1).symm
  have hb1 : B 1=(1-s)*F 1 := by
    simp [B,s,correctedMultiplierKernel,correctedSplitDensity,one_ne_zero]
  have hp : (∑ k ∈ P, B k)=(s+1)*(∑ k ∈ P, F k)+
      ∑ k ∈ P, kernelJ χ (k/(1+k))*F k := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk0,hk1⟩ := (Finset.mem_filter.mp hk).2
    have hki : 1/k≠1 := by
      intro h
      apply hk1
      simpa only [one_mul] using ((div_eq_iff hk0).mp h).symm
    have hd : 1+k≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hk1
    have hr : 1/(1+1/k)=k/(1+k) := by
      have h : 1+1/k=(1+k)/k := by
        rw [add_div,div_self hk0,add_comm]
      rw [h,one_div_div]
    unfold B correctedMultiplierKernel correctedSplitDensity
    rw [if_neg (div_ne_zero one_ne_zero hk0),if_neg hki,if_neg hki,sub_zero,hr]
    change (s+1+kernelJ χ (k/(1+k)))*F k=_
    ring
  change (∑ k ∈ S, B k)=(s+1)*(∑ k ∈ S, F k)-2*s*F 1+_
  rw [hb,hp,hb1,hf]
  ring

/-- The actual weighted sixth moment after Mellin contraction.
This does not assume any character-sum evaluation or boundary
constant: they enter through separate earlier theorems. -/
theorem weightedRefinementMoment_sixth_contract (ψ ε χ : K → ℂ)
    (η ηi : I → K → ℂ) (e : I) (hfam : MellinFamily η ηi e)
    (hε : IsQuadraticRefinement ψ ε)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (Fintype.card K : ℂ)*weightedRefinementMoment ψ ε χ η ηi e 2=
      2*gaussSumK χ ψ*(∑ k ∈ (nonzeroK : Finset K), sixthMomentFiber χ k)-
      2*(Fintype.card K : ℂ)*gaussSumK χ ψ*sixthMomentFiber χ 1+
      gaussSumK χ ψ*(∑ k ∈ (puncturedK : Finset K),
        kernelJ χ (k/(1+k))*sixthMomentFiber χ k) := by
  classical
  let s : ℂ := Fintype.card K
  let g := gaussSumK χ ψ
  let S : Finset K := nonzeroK
  let F := sixthMomentFiber χ
  let B := correctedMultiplierKernel χ
  let M : I → ℂ := fun r => mixedRefinementMoment ψ ε (η r) (ηi r) χ 2
  let f : I → ℂ := fun r => mellinTransform (η r) B*(s*M r)
  have hs : s-1≠0 := by
    intro h
    have hh : s=1 := sub_eq_zero.mp h
    dsimp [s] at hh
    have hc : Fintype.card K=1 := by exact_mod_cast hh
    have hlt : 1<Fintype.card K := Fintype.one_lt_card
    omega
  have hM : ∀ r, s*M r=g*mellinTransform (η r) F := by
    intro r
    exact mixedRefinementMoment_sixth_fiber ψ ε (η r) (ηi r) χ hε
      (hfam.inverse r) hχ0 hmul hcube hn hzero hadd hsquare hψn
  have hsum : (∑ r : I, f r)=g*((s-1)*∑ k ∈ S, B (1/k)*F k) := by
    unfold f
    simp_rw [hM]
    have he : (∑ r : I, mellinTransform (η r) B*(g*mellinTransform (η r) F))=
        g*(∑ r : I, mellinTransform (η r) B*mellinTransform (η r) F) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [he,mellinMoment_contraction η ηi B F hfam.inverse hfam.orth]
  have htriv (H : K → ℂ) : mellinTransform (η e) H=∑ k ∈ S, H k := by
    unfold mellinTransform
    apply Finset.sum_congr rfl
    intro k hk
    rw [hfam.trivial k (Finset.mem_filter.mp hk).2,one_mul]
  have hfe : f e=(s-1)^2*(g*(∑ k ∈ S, F k)) := by
    unfold f
    rw [hM,htriv B,htriv F]
    exact congrArg (fun z : ℂ => z*(g*(∑ k ∈ S, F k)))
      (correctedMultiplier_total χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn)
  have hnon : (∑ r ∈ (Finset.univ : Finset I).erase e,
      mellinMultiplier ψ (ηi r)*(s*M r))=
        ∑ r ∈ (Finset.univ : Finset I).erase e, f r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr0 := (Finset.mem_erase.mp hr).1
    rw [correctedMultiplier_mellin χ ψ (η r) (ηi r) hχ0 hmul hcube hn
      hzero hadd hsquare hψn ω hω (hfam.inverse r)
      (hfam.sumZero r hr0) (hfam.sumInvZero r hr0)]
  have hV : (s-1)*(s*weightedRefinementMoment ψ ε χ η ηi e 2)=
      ∑ r ∈ (Finset.univ : Finset I).erase e, f r := by
    rw [← hnon]
    unfold weightedRefinementMoment
    change (s-1)*(s*((∑ r ∈ (Finset.univ : Finset I).erase e,
      mellinMultiplier ψ (ηi r)*M r)/(s-1)))=_
    have he : (∑ r ∈ (Finset.univ : Finset I).erase e,
      mellinMultiplier ψ (ηi r)*(s*M r))=
      s*(∑ r ∈ (Finset.univ : Finset I).erase e,mellinMultiplier ψ (ηi r)*M r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [he]
    field_simp [hs] <;> ring
  have hpart := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ e)
  rw [← hV,hfe,hsum] at hpart
  have hker := correctedMultiplier_sixth_kernel χ F
  change (∑ k ∈ S, B (1/k)*F k)=(s+1)*(∑ k ∈ S,F k)-2*s*F 1+
    (∑ k ∈ (puncturedK : Finset K), kernelJ χ (k/(1+k))*F k) at hker
  rw [hker] at hpart
  change s*weightedRefinementMoment ψ ε χ η ηi e 2=
    2*g*(∑ k ∈ S,F k)-2*s*g*F 1+g*(∑ k ∈ (puncturedK : Finset K),
      kernelJ χ (k/(1+k))*F k)
  apply mul_left_cancel₀ hs
  linear_combination hpart

theorem sixth_scalar_assembly (s g V A E J B : ℂ) (hs : s≠0)
    (hg : g^2=s)
    (hA : A=2*(g-1)*(s-1)+3*s*(1-g)+g*(1-g)*(g-2))
    (hE : E=3*g-s-2) (hJ : J=4*(g-1)+3*s*(2*g-s-1)+g*B)
    (hV : s*V=2*g*A-2*s*g*E+g*J) :
    V=B-4*s+9*g-4-s*g := by
  rw [hA,hE,hJ] at hV
  apply mul_left_cancel₀ hs
  linear_combination hV+(B-2*g^2-4*s-4+6*g)*hg

/-- Section 83 complete sixth moment in terms of the actual
terminal correlation of section 84. -/
theorem weightedRefinementMoment_sixth (ψ ε χ : K → ℂ)
    (η ηi : I → K → ℂ) (e : I) (hfam : MellinFamily η ηi e)
    (hε : IsQuadraticRefinement ψ ε)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    weightedRefinementMoment ψ ε χ η ηi e 2=
      finalCorrelation χ ψ-3*(Fintype.card K : ℂ)+
        (6-(Fintype.card K : ℂ))*gaussSumK χ ψ-1 := by
  have hs : (Fintype.card K : ℂ)≠0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
  have hV := sixth_scalar_assembly _ _ _ _ _ _ _ hs
    (gaussSum_square_card χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn)
    (sixthMomentFiber_total χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω)
    (sixthMomentFiber_one_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn)
    (sixthMomentFiber_weighted χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω)
    (weightedRefinementMoment_sixth_contract ψ ε χ η ηi e hfam hε hχ0 hmul hcube hn
      hzero hadd hsquare hψn ω hω)
  have hC := finalCorrelation_sixth_boundary χ ψ hχ0 hmul hcube hn hzero hadd
    hsquare hψn ω hω
  linear_combination hV-hC

/-- The complete base-field residual, now with no moment or
correlation evaluation among its hypotheses. -/
theorem mellinResidual_value (ψ ε χ : K → ℂ)
    (η ηi : I → K → ℂ) (e : I) (hfam : MellinFamily η ηi e)
    (hε : IsQuadraticRefinement ψ ε)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    mellinResidual ψ ε χ η ηi e=(Fintype.card K : ℂ)^2+
      (Fintype.card K : ℂ)-1+gaussSumK χ ψ := by
  rw [mellinResidual_as_weightedMoments,
    weightedRefinementMoment_sixth ψ ε χ η ηi e hfam hε hχ0 hmul hcube hn
      hzero hadd hsquare hψn ω hω,
    weightedRefinementMoment_fourth ψ ε χ η ηi e hε hfam.inverse hfam.orth
      hfam.trivial hfam.sumZero hfam.sumInvZero hχ0 hmul hcube hn
      hzero hadd hsquare hψn ω hω,
    finalCorrelation_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω]
  ring

end SixthAssembly
end ApnRigidity
