import ApnRigidity.SixthKernel
import ApnRigidity.MomentConvolution

open scoped BigOperators Classical

namespace ApnRigidity

section SixthCompletion
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def sixthCorrelationTerm (χ ψ : K → ℂ) (w u v : K) : ℂ :=
  if u=v then 0 else χ w*(χ u)^2*kernelJ χ (v*(1+u)/(u+v))*
    ψ (w*u+phiKernel w*v)

/-- The terminal correlation is the completion in u,v of the
contracted sixth kernel. The substitution is d=u+v, not a
restriction to a proper subset of the original summation. -/
theorem finalCorrelation_as_sixthCompletion (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) :
    finalCorrelation χ ψ=∑ w ∈ (puncturedK : Finset K), ∑ u : K, ∑ v : K,
      sixthCorrelationTerm χ ψ w u v := by
  classical
  unfold finalCorrelation puncturedK
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w≠0 ∧ w≠1
  · rw [if_pos hw]
    simp only [hw.1,hw.2,false_or]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    let f : K → ℂ := fun d => if d=0 then 0 else
      χ w*(χ u)^2*kernelJ χ (u+(u^2+u)/d)*ψ (pKernel w*u+phiKernel w*d)
    change (∑ d : K, f d)=_
    rw [← Equiv.sum_comp (translationEquivOC u) f]
    apply Finset.sum_congr rfl
    intro v _
    change f (v+u)=sixthCorrelationTerm χ ψ w u v
    unfold f sixthCorrelationTerm
    by_cases h : u=v
    · subst v
      simp [add_self_charTwo]
    · have hne : v+u≠0 := add_ne_zero_of_ne_charTwo (Ne.symm h)
      rw [if_neg hne,if_neg h]
      have harg : u+(u^2+u)/(v+u)=v*(1+u)/(u+v)+1 := by
        have hne' : u+v≠0 := add_ne_zero_of_ne_charTwo h
        have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
        rw [add_comm v u]
        field_simp [hne']
        ring_nf <;> simp [htwo]
      rw [harg,kernelJ_translate_one χ hχ0]
      have hphase : pKernel w*u+phiKernel w*(v+u)=w*u+phiKernel w*v := by
        rw [phiKernel_add_p w hw.2]
        have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
        ring_nf <;> simp [htwo]
      rw [hphase]
  · have hn : w=0 ∨ w=1 := by
      by_contra h
      exact hw ⟨fun h0 => h (Or.inl h0),fun h1 => h (Or.inr h1)⟩
    rcases hn with rfl | rfl <;> simp

theorem sum_complete_punctured_sixth (f : K → ℂ) :
    (∑ u : K, f u)=(∑ u ∈ (puncturedK : Finset K), f u)+f 0+f 1 := by
  unfold puncturedK
  rw [sum_remove_zero_one]
  ring

theorem sixthCorrelation_zero_left (χ ψ : K → ℂ) (hχ0 : χ 0=0) (w v : K) :
    sixthCorrelationTerm χ ψ w 0 v=0 := by
  unfold sixthCorrelationTerm
  by_cases h : (0 : K)=v <;> simp [h,hχ0]

theorem sixthCorrelation_one_left (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (w : K) (hw : w∈(puncturedK : Finset K)) :
    (∑ v : K, sixthCorrelationTerm χ ψ w 1 v)=χ w := by
  classical
  obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
  have hp0 : phiKernel w≠0 := by
    unfold phiKernel
    exact div_ne_zero (pow_ne_zero 3 hw0)
      (pow_ne_zero 2 (by simpa only [add_comm] using add_one_ne_zero_charTwo hw1))
  have hphase : ψ (w+phiKernel w)=1 := by
    rw [phiKernel_add_p w hw1,← add_assoc,add_self_charTwo,zero_add,
      pKernel_phase_one ψ hzero hadd hsquare w hw1]
  have he : (∑ v : K, sixthCorrelationTerm χ ψ w 1 v)=
      ∑ v : K, (-χ w*ψ (w+phiKernel w*v)+(if v=1 then χ w else 0)) := by
    apply Finset.sum_congr rfl
    intro v _
    unfold sixthCorrelationTerm
    by_cases hv : v=1
    · subst v
      simp [hphase]
    · rw [if_neg (Ne.symm hv),if_neg hv]
      simp only [add_self_charTwo,mul_zero,zero_div,mul_one,add_zero,
        cubic_character_one χ hcube,one_pow,one_mul]
      rw [kernelJ_zero χ hχ0 hmul hcube hn]
      ring
  rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  have hsum : (∑ v : K, ψ (w+phiKernel w*v))=0 := by
    simp_rw [hadd]
    rw [← Finset.mul_sum,additive_sum_zero_scaled ψ hadd hψn _ hp0,mul_zero]
  rw [hsum,mul_zero,zero_add]
  simp

theorem sixthCorrelation_zero_right (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) (w u : K) (hu : u≠0) :
    sixthCorrelationTerm χ ψ w u 0= -χ w*(χ u)^2*ψ (w*u) := by
  unfold sixthCorrelationTerm
  rw [if_neg hu]
  simp only [zero_mul,zero_div,add_zero]
  rw [kernelJ_zero χ hχ0 hmul hcube hn]
  ring

theorem sixthCorrelation_one_right (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) (w u : K) (hu : u≠1) :
    sixthCorrelationTerm χ ψ w u 1= -χ w*(χ u)^2*ψ (w*u+phiKernel w) := by
  unfold sixthCorrelationTerm
  rw [if_neg hu,one_mul,add_comm 1 u,div_self (add_one_ne_zero_charTwo hu),
    kernelJ_one χ hχ0 hmul hcube hn,mul_one]
  ring

/-- All boundary terms of the completion are disjoint: first
u=1 (with all v), then v=0 or 1 for punctured u. The u=0 row
vanishes by the zero extension of the cubic character. -/
theorem finalCorrelation_sixth_boundary (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    finalCorrelation χ ψ=sixthRawCorrelation χ ψ-(Fintype.card K : ℂ)+
      3*gaussSumK χ ψ-3 := by
  classical
  let P : Finset K := puncturedK
  let T := sixthCorrelationTerm χ ψ
  let g := gaussSumK χ ψ
  let s : ℂ := Fintype.card K
  rw [finalCorrelation_as_sixthCompletion χ ψ hχ0]
  have he : (∑ w ∈ P, ∑ u : K, ∑ v : K, T w u v)=
      (∑ w ∈ P, ∑ u ∈ P, ∑ v ∈ P, T w u v)+
      (∑ w ∈ P, χ w)+
      (∑ w ∈ P, ∑ u ∈ P, T w u 0)+
      (∑ w ∈ P, ∑ u ∈ P, T w u 1) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [sum_complete_punctured_sixth (fun u : K => ∑ v : K, T w u v)]
    have h0 : (∑ v : K, T w 0 v)=0 := by
      apply Finset.sum_eq_zero
      intro v _
      exact sixthCorrelation_zero_left χ ψ hχ0 w v
    rw [h0,add_zero,sixthCorrelation_one_left χ ψ hχ0 hmul hcube hn
      hzero hadd hsquare hψn w hw]
    have hinner : (∑ u ∈ P, ∑ v : K, T w u v)=
        (∑ u ∈ P, ∑ v ∈ P, T w u v)+(∑ u ∈ P, T w u 0)+(∑ u ∈ P, T w u 1) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      exact sum_complete_punctured_sixth (T w u)
    rw [hinner]
    ring
  change (∑ w ∈ P, ∑ u : K, ∑ v : K, T w u v)=_
  rw [he,punctured_character_sum χ hχ0 hmul hcube hn]
  have hB0 : (∑ w ∈ P, ∑ u ∈ P, T w u 0)=2*g-1 := by
    have hh : (∑ w ∈ P, ∑ u ∈ P, T w u 0)=
        ∑ w ∈ P, -χ w*(g*χ w-ψ w) := by
      apply Finset.sum_congr rfl
      intro w _
      have hu := punctured_square_gauss_at χ ψ hχ0 hmul hcube hn hzero hsquare w
      rw [← hu,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu'
      unfold T
      rw [sixthCorrelation_zero_right χ ψ hχ0 hmul hcube hn w u
        (Finset.mem_filter.mp hu').2.1]
      ring
    rw [hh]
    have hp : (∑ w ∈ P, -χ w*(g*χ w-ψ w))=
        -g*(∑ w ∈ P, (χ w)^2)+(∑ w ∈ P, χ w*ψ w) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [hp,punctured_square_character_sum χ hχ0 hmul hcube hn,
      punctured_gauss χ ψ hχ0 hmul hcube hzero hadd hsquare ω hω]
    ring
  have hB1 : (∑ w ∈ P, ∑ u ∈ P, T w u 1)= -s+g-1 := by
    have hh : (∑ w ∈ P, ∑ u ∈ P, T w u 1)=
        ∑ w ∈ P, -χ w*ψ w*(g*χ w-ψ w) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hw1 := (Finset.mem_filter.mp hw).2.2
      have hu := punctured_square_gauss_at χ ψ hχ0 hmul hcube hn hzero hsquare w
      rw [← hu,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu'
      unfold T
      rw [sixthCorrelation_one_right χ ψ hχ0 hmul hcube hn w u
        (Finset.mem_filter.mp hu').2.2,hadd,phiKernel_phase ψ hzero hadd hsquare w hw1]
      ring
    rw [hh]
    have hp : (∑ w ∈ P, -χ w*ψ w*(g*χ w-ψ w))=
        -g*(∑ w ∈ P, (χ w)^2*ψ w)+(∑ w ∈ P, χ w) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      have hψ : (ψ w)^2=1 := by rw [pow_two,← hadd,add_self_charTwo,hzero]
      linear_combination χ w*hψ
    rw [hp,punctured_character_sum χ hχ0 hmul hcube hn]
    have hgauss := punctured_square_gauss_at χ ψ hχ0 hmul hcube hn hzero hsquare (1 : K)
    rw [cubic_character_one χ hcube,additive_character_one ψ hzero hadd hsquare ω hω,
      mul_one] at hgauss
    simp only [one_mul] at hgauss
    rw [hgauss]
    have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
    change g^2=s at hg
    change -g*(g-1)+(-1)=_
    linear_combination -hg
  rw [hB0,hB1]
  have hraw : (∑ w ∈ P, ∑ u ∈ P, ∑ v ∈ P, T w u v)=sixthRawCorrelation χ ψ := rfl
  rw [hraw]
  change sixthRawCorrelation χ ψ+(-1)+(2*g-1)+(-s+g-1)=_
  ring

end SixthCompletion
end ApnRigidity
