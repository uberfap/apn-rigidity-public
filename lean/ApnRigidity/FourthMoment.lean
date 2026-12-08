import ApnRigidity.SplitCorrection

open scoped BigOperators Classical

namespace ApnRigidity

section FourthMoment
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- At each fixed additive sum, the two refinements cancel.
The variable u is the last coordinate of the inverse row. -/
theorem mixedRefinementMoment_fourth_expand (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1) :
    mixedRefinementMoment ψ ε η ηi χ 1=
      ∑ u : K, ∑ t : K, ∑ x : K,
        η (x*(t+x))*ηi (u*(t+u))*χ u*
          ψ (x*(t+x)+u*(t+u)) := by
  classical
  let δ : K → ℂ := fun x => ε x*ψ x
  let W : K → K → K → ℂ := fun u t x =>
    η (x*(t+x))*ηi (u*(t+u))*χ u*ψ (x*(t+x)+u*(t+u))
  have hδ := refinement_dual_law ψ ε hε hzero hadd
  have he : mixedRefinementMoment ψ ε η ηi χ 1=
      ∑ t : K, ∑ x : K, ∑ u : K, W u t x := by
    rw [mixedRefinementMoment_fourth_conv ψ ε η ηi χ hzero hadd hn]
    unfold momentConv
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    let f : K → ℂ := fun y =>
      ((η x*ε x)*(η (t+x)*ε (t+x)))*
        ((ηi y*δ y)*((ηi (t+y)*χ (t+y))*δ (t+y)))
    change (∑ y : K, f y)=_
    rw [← Equiv.sum_comp (translationEquivOC t) f]
    apply Finset.sum_congr rfl
    intro u _
    have htu : t+(u+t)=u := by
      rw [add_comm u t,← add_assoc,add_self_charTwo,zero_add]
    have htx : x+(t+x)=t := by
      rw [add_comm t x,← add_assoc,add_self_charTwo,zero_add]
    have hut : (u+t)+u=t := by
      rw [add_comm u t,add_assoc,add_self_charTwo,add_zero]
    have hxp := refinement_pair_phase ψ ε hε hzero hadd x (t+x)
    rw [htx] at hxp
    have hyp := refinement_pair_phase ψ δ hδ hzero hadd (u+t) u
    rw [hut] at hyp
    have hcancel : ε t*δ t=1 :=
      refinement_inverse ψ ε hε hzero hadd hsquare t
    change f (u+t)=W u t x
    unfold f W
    rw [htu]
    calc
      _=η (x*(t+x))*ηi (u*(t+u))*χ u*
        ((ε x*ε (t+x))*(δ (u+t)*δ u)) := by
          rw [hη.2.2.1,hη.2.2.2.1,add_comm t u]
          ring
      _=η (x*(t+x))*ηi (u*(t+u))*χ u*
        ((ε t*ψ (x*(t+x)))*(δ t*ψ ((u+t)*u))) := by rw [hxp,hyp]
      _=η (x*(t+x))*ηi (u*(t+u))*χ u*
        ((ε t*δ t)*(ψ (x*(t+x))*ψ (u*(t+u)))) := by
          rw [add_comm t u,mul_comm u (u+t)]
          ring
      _=_ := by rw [hcancel,one_mul,← hadd]
  rw [he]
  change (∑ t : K, ∑ x : K, ∑ u : K, W u t x)=
    ∑ u : K, ∑ t : K, ∑ x : K, W u t x
  calc
    _=∑ t : K, ∑ u : K, ∑ x : K, W u t x := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

/-- Scaling by u squared gives the cubic character, not its inverse.
This is the scale integration used in the fourth moment. -/
def fourthPairProduct (v z : K) : K := z*(z+(1+v))

/-- Normalize the nonzero last variable and integrate its scale.
This removes every quadratic refinement from the fourth moment. -/
theorem mixedRefinementMoment_fourth_scale (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hψn : ∃ t, ψ t≠1) :
    mixedRefinementMoment ψ ε η ηi χ 1=
      gaussSumK χ ψ*(∑ v : K, ∑ z : K,
        η (fourthPairProduct v z)*ηi v*χ (fourthPairProduct v z+v)) := by
  classical
  rw [mixedRefinementMoment_fourth_expand ψ ε η ηi χ hε hη hzero hadd hsquare hψn]
  let W : K → K → K → ℂ := fun u t x =>
    η (x*(t+x))*ηi (u*(t+u))*χ u*ψ (x*(t+x)+u*(t+u))
  let V : K → K → K → ℂ := fun u v z =>
    η (fourthPairProduct v z)*ηi v*χ u*
      ψ (u^2*(fourthPairProduct v z+v))
  have he : (∑ u : K, ∑ t : K, ∑ x : K, W u t x)=
      ∑ u : K, ∑ v : K, ∑ z : K, V u v z := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u=0
    · simp [W,V,hu,hχ0]
    · let e : K ≃ K := (translationEquivOC (1 : K)).trans (scaleEquivGC u hu)
      have ht := Equiv.sum_comp e (fun t : K => ∑ x : K, W u t x)
      change (∑ v : K, ∑ x : K, W u (u*(v+1)) x)=_ at ht
      rw [← ht]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Equiv.sum_comp (scaleEquivGC u hu) (fun x : K => W u (u*(v+1)) x)]
      apply Finset.sum_congr rfl
      intro z _
      change W u (u*(v+1)) (u*z)=V u v z
      have hP : (u*z)*(u*(v+1)+u*z)=u^2*fourthPairProduct v z := by
        unfold fourthPairProduct
        ring
      have hQ : u*(u*(v+1)+u)=u^2*v := by
        rw [mul_add u v 1,mul_one,add_assoc,add_self_charTwo,add_zero]
        ring
      unfold W V
      rw [hP,hQ,show u^2*fourthPairProduct v z+u^2*v=
        u^2*(fourthPairProduct v z+v) by ring,hη.2.2.1,hη.2.2.2.1]
      calc
        _=(η (u^2)*ηi (u^2))*
          (η (fourthPairProduct v z)*ηi v*χ u*ψ (u^2*(fourthPairProduct v z+v))) := by ring
        _=_ := by rw [hη.2.2.2.2 _ (pow_ne_zero 2 hu),one_mul]
  change (∑ u : K, ∑ t : K, ∑ x : K, W u t x)=_
  rw [he]
  have hswap : (∑ u : K, ∑ v : K, ∑ z : K, V u v z)=
      ∑ v : K, ∑ z : K, ∑ u : K, V u v z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_comm
  rw [hswap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold V
  have hf :
      (∑ u : K, η (fourthPairProduct v z)*ηi v*χ u*
        ψ (u^2*(fourthPairProduct v z+v)))=
        (η (fourthPairProduct v z)*ηi v)*
        (∑ u : K, χ u*ψ (u^2*(fourthPairProduct v z+v))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hf,cubic_scale_square_sum χ ψ hχ0 hmul hcube hn hzero hsquare]
  ring

/-- The nonzero-v fibre of the normalized pair-product map is
exactly the quadratic root set, with its actual multiplicity. -/
theorem fourthPair_fiber_sum (F : K → ℂ) (v : K) (hv : v≠0) :
    (∑ z : K, F (fourthPairProduct v z/v))=
      ∑ k : K, ((quadraticRoots (1+v) (k*v)).card : ℂ)*F k := by
  classical
  have he := Finset.sum_fiberwise' (Finset.univ : Finset K)
    (fun z : K => fourthPairProduct v z/v) F
  rw [← he]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (Finset.univ : Finset K).filter (fun z => fourthPairProduct v z/v=k)=
      quadraticRoots (1+v) (k*v) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_quadraticRoots]
    rw [div_eq_iff hv]
    unfold fourthPairProduct
    rw [show z*(z+(1+v))=z^2+(1+v)*z by ring]
  rw [hs,Finset.sum_const,nsmul_eq_mul]

/-- The inversion map preserves the twice-punctured projective
line. Unlike totalized division, the finite reindexing has no
exceptional zero terms. -/
theorem punctured_reciprocal_sum (f : K → ℂ) :
    (∑ v ∈ (puncturedK : Finset K), f (1/v))=
      ∑ v ∈ (puncturedK : Finset K), f v := by
  classical
  apply Finset.sum_bij (fun v _ => 1/v)
  · intro v hv
    obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero one_ne_zero hv0,?_⟩
    intro h
    apply hv1
    have hh := (div_eq_iff hv0).mp h
    simpa only [one_mul] using hh.symm
  · intro a ha b hb h
    have hh := congrArg (fun z : K => 1/z) h
    simpa only [reciprocal_involution 1 _ (one_ne_zero : (1 : K)≠0)] using hh
  · intro v hv
    obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
    have hh : 1/v≠1 := by
      intro h
      apply hv1
      have h' := (div_eq_iff hv0).mp h
      simpa only [one_mul] using h'.symm
    exact ⟨1/v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero one_ne_zero hv0,hh⟩,
      reciprocal_involution 1 v one_ne_zero⟩
  · intros
    rfl

/-- The signed quadratic fibre density is the already derived
kernel J. This proves it at every k, including k=0 and k=1. -/
theorem fourthPair_density (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hψn : ∃ t, ψ t≠1) (k : K) :
    (∑ v ∈ (nonzeroK : Finset K),
      χ v*((quadraticRoots (1+v) (k*v)).card : ℂ))=kernelJ χ k := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  let f : K → ℂ := fun v => χ v*ψ (k*v/(1+v)^2)
  have he : (∑ v ∈ S, χ v*((quadraticRoots (1+v) (k*v)).card : ℂ))=
      (∑ v ∈ S, χ v)+(∑ v ∈ P, f v) := by
    have hpoint : ∀ v ∈ S, χ v*((quadraticRoots (1+v) (k*v)).card : ℂ)=
        χ v+(if v=1 then 0 else f v) := by
      intro v hv
      by_cases hv1 : v=1
      · subst v
        rw [add_self_charTwo,quadratic_zero_linear_card]
        simp
      · rw [quadratic_card_character ψ hzero hadd hsquare hψn _ _
          (by simpa only [add_comm] using add_one_ne_zero_charTwo hv1),
          if_neg hv1]
        unfold f
        ring
    rw [Finset.sum_congr rfl hpoint,Finset.sum_add_distrib]
    congr 1
    have hfilter : S.filter (fun v : K => v≠1)=P := by
      ext v
      simp only [S,P,nonzeroK,puncturedK,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← hfilter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v=1 <;> simp [h]
  obtain ⟨c,hc,hnc⟩ := hn
  have hsum : (∑ v ∈ S, χ v)=0 := by
    unfold S nonzeroK
    rw [nonzero_sum_complete,multiplicative_sum_zero χ hmul c hc hnc,hχ0,sub_zero]
  rw [he,hsum,zero_add,kernelJ_as_phase χ ψ hχ0 hmul hcube ⟨c,hc,hnc⟩
    hzero hadd hsquare hψn]
  have ht := punctured_translate_one f
  change (∑ v ∈ P, f (v+1))=∑ v ∈ P, f v at ht
  have hr := punctured_reciprocal_sum (fun v : K => f (v+1))
  change (∑ v ∈ P, f (1/v+1))=∑ v ∈ P, f (v+1) at hr
  rw [← ht,← hr]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
  have h1 : (1 : K)+(1/v+1)=1/v := by
    rw [add_comm (1/v) 1,← add_assoc,add_self_charTwo,zero_add]
  have h2 : (1/v+1)=(v+1)/v := by field_simp [hv0] <;> ring
  have h3 : k*(1/v+1)/(1/v)^2=k*(v^2+v) := by
    field_simp [hv0] <;> ring
  unfold f
  rw [h1,h3,h2]

/-- Full all-frequency fourth moment, equation (3) of §82.
No inverse-character sum-zero condition is imposed on eta;
in particular the trivial row is included. -/
theorem mixedRefinementMoment_fourth_mellin (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hψn : ∃ t, ψ t≠1) :
    mixedRefinementMoment ψ ε η ηi χ 1=
      gaussSumK χ ψ*mellinTransform η (fun k => χ (1+k)*kernelJ χ k) := by
  classical
  rw [mixedRefinementMoment_fourth_scale ψ ε η ηi χ hε hη hχ0 hmul hcube hn
    hzero hadd hsquare hψn]
  congr 1
  let S : Finset K := nonzeroK
  let W : K → K → ℂ := fun v z =>
    η (fourthPairProduct v z)*ηi v*χ (fourthPairProduct v z+v)
  let F : K → ℂ := fun k => η k*χ (1+k)
  have hcut : (∑ v : K, ∑ z : K, W v z)=∑ v ∈ S, ∑ z : K, W v z := by
    unfold S nonzeroK
    rw [nonzero_sum_complete]
    simp [W,hη.2.1]
  change (∑ v : K, ∑ z : K, W v z)=_
  rw [hcut]
  have he : (∑ v ∈ S, ∑ z : K, W v z)=
      ∑ v ∈ S, χ v*(∑ k : K, ((quadraticRoots (1+v) (k*v)).card : ℂ)*F k) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv0 := (Finset.mem_filter.mp hv).2
    rw [← fourthPair_fiber_sum F v hv0,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    unfold W F
    rw [inverseCharacter_div η ηi hη _ v hv0]
    have hp : (1+fourthPairProduct v z/v)*v=fourthPairProduct v z+v := by
      field_simp [hv0] <;> ring
    rw [← hp,hmul]
    ring
  rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hgroup : (∑ k : K, ∑ v ∈ S,
      χ v*(((quadraticRoots (1+v) (k*v)).card : ℂ)*F k))=
      ∑ k : K, F k*kernelJ χ k := by
    apply Finset.sum_congr rfl
    intro k _
    calc
      _=F k*(∑ v ∈ S, χ v*((quadraticRoots (1+v) (k*v)).card : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _=_ := by rw [fourthPair_density χ ψ hχ0 hmul hcube hn
        hzero hadd hsquare hψn]
  rw [hgroup]
  unfold mellinTransform
  rw [nonzero_sum_complete]
  simp [F,hη.1,mul_assoc]

end FourthMoment
end ApnRigidity


namespace ApnRigidity

section WeightedMoments
variable {K I : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype I]

/-- Absorb the constant -s in the multiplier as a delta function
at the identity of the multiplicative group. -/
noncomputable def correctedMultiplierKernel (χ : K → ℂ) (r : K) : ℂ :=
  correctedSplitDensity χ r-(if r=1 then (Fintype.card K : ℂ) else 0)

noncomputable def weightedRefinementMoment (ψ ε χ : K → ℂ)
    (η ηi : I → K → ℂ) (e : I) (n : ℕ) : ℂ :=
  (∑ r ∈ (Finset.univ : Finset I).erase e,
    mellinMultiplier ψ (ηi r)*mixedRefinementMoment ψ ε (η r) (ηi r) χ n)/
      ((Fintype.card K : ℂ)-1)

theorem mellinResidual_as_weightedMoments (ψ ε χ : K → ℂ)
    (η ηi : I → K → ℂ) (e : I) :
    mellinResidual ψ ε χ η ηi e=
      weightedRefinementMoment ψ ε χ η ηi e 2-
        5*weightedRefinementMoment ψ ε χ η ηi e 1 := by
  classical
  unfold mellinResidual weightedRefinementMoment
  simp_rw [offDiagonalMoment_as_mixed]
  have he : (∑ r ∈ (Finset.univ : Finset I).erase e,
      mellinMultiplier ψ (ηi r)*(mixedRefinementMoment ψ ε (η r) (ηi r) χ 2-
        5*mixedRefinementMoment ψ ε (η r) (ηi r) χ 1))=
      ∑ r ∈ (Finset.univ : Finset I).erase e,
        (mellinMultiplier ψ (ηi r)*mixedRefinementMoment ψ ε (η r) (ηi r) χ 2-
          5*(mellinMultiplier ψ (ηi r)*mixedRefinementMoment ψ ε (η r) (ηi r) χ 1)) := by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem correctedMultiplier_mellin (χ ψ η ηi : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0)
    (hη : IsInverseCharacterPair η ηi)
    (hsum : (∑ x : K, η x)=0) (hsumi : (∑ x : K, ηi x)=0) :
    mellinMultiplier ψ ηi=mellinTransform η (correctedMultiplierKernel χ) := by
  classical
  rw [mellinMultiplier_correctedSplit χ ψ η ηi hχ0 hmul hcube hn
    hzero hadd hsquare hψn ω hω hη hsum hsumi]
  unfold mellinTransform correctedMultiplierKernel
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hdelta : (∑ r ∈ Finset.univ.filter (fun r : K => r≠0),
    η r*(if r=1 then (Fintype.card K : ℂ) else 0))=(Fintype.card K : ℂ) := by
    have hpoint : ∀ r : K, η r*(if r=1 then (Fintype.card K : ℂ) else 0)=
        if r=1 then (Fintype.card K : ℂ) else 0 := by
      intro r
      by_cases h : r=1
      · subst r
        simp [inverseCharacter_one η ηi hη]
      · simp [h]
    simp_rw [hpoint]
    simp [one_ne_zero]
  rw [hdelta] <;> rfl

/-- The extension of the multiplier to the trivial frequency is
exactly (s-1)^2, rather than the uncorrected split value. -/
theorem correctedMultiplier_total (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    (∑ r ∈ (nonzeroK : Finset K), correctedMultiplierKernel χ r)=
      ((Fintype.card K : ℂ)-1)^2 := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  let s : ℂ := Fintype.card K
  let B := correctedMultiplierKernel χ
  have hP : S.erase 1=P := by
    ext x
    simp [S,P,nonzeroK,puncturedK,and_comm]
  have h1 : (1 : K)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero⟩
  have hcut : (∑ r ∈ S, B r)=(∑ r ∈ P, B r)+B 1 := by
    rw [← hP]
    exact (Finset.sum_erase_add S B h1).symm
  have hB1 : B 1=1-s := by
    simp [B,correctedMultiplierKernel,correctedSplitDensity,s,one_ne_zero]
  have hB : ∀ r ∈ P, B r=s+1+kernelJ χ (1/(1+r)) := by
    intro r hr
    obtain ⟨hr0,hr1⟩ := (Finset.mem_filter.mp hr).2
    simp [B,correctedMultiplierKernel,correctedSplitDensity,s,hr0,hr1]
  have hJ : (∑ r ∈ P, kernelJ χ (1/(1+r)))=2 := by
    have ht := punctured_translate_one (fun r : K => kernelJ χ (1/r))
    change (∑ r ∈ P, kernelJ χ (1/(r+1)))=
      ∑ r ∈ P, kernelJ χ (1/r) at ht
    calc
      _=∑ r ∈ P, kernelJ χ (1/(r+1)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [add_comm 1 r]
      _=∑ r ∈ P, kernelJ χ (1/r) := ht
      _=∑ r ∈ P, kernelJ χ r := punctured_reciprocal_sum (kernelJ χ)
      _=2 := by
        unfold P puncturedK
        rw [sum_remove_zero_one,kernelJ_total_zero χ ψ hχ0 hmul hcube hn
          hzero hadd hsquare hψn,kernelJ_zero χ hχ0 hmul hcube hn,
          kernelJ_one χ hχ0 hmul hcube hn]
        ring
  have hcard : (∑ r ∈ P, (s+1 : ℂ))=(s-2)*(s+1) := by
    unfold P puncturedK
    rw [sum_remove_zero_one]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change s*(s+1)-(s+1)-(s+1)=_
    ring
  change (∑ r ∈ S, B r)=(s-1)^2
  rw [hcut,hB1,Finset.sum_congr rfl hB,Finset.sum_add_distrib,hcard,hJ]
  ring

/-- The paired inverse argument gives the joint cubic Jacobi
kernel. At k=1 its weight vanishes, regardless of the multiplier. -/
theorem correctedMultiplier_fourth_kernel (χ : K → ℂ) (hχ0 : χ 0=0) :
    (∑ k ∈ (nonzeroK : Finset K),
      correctedMultiplierKernel χ (1/k)*(χ (1+k)*kernelJ χ k))=
      ((Fintype.card K : ℂ)+1)*
        (∑ k ∈ (nonzeroK : Finset K), χ (1+k)*kernelJ χ k)+fourthJoint χ := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  let s : ℂ := Fintype.card K
  let F : K → ℂ := fun k => χ (1+k)*kernelJ χ k
  let R : K → ℂ := fun k => F k*kernelJ χ (k/(1+k))
  have hpoint : ∀ k ∈ S, correctedMultiplierKernel χ (1/k)*F k=
      (s+1)*F k+R k := by
    intro k hk
    have hk0 := (Finset.mem_filter.mp hk).2
    by_cases hk1 : k=1
    · subst k
      simp [F,R,add_self_charTwo,hχ0]
    · have hki : 1/k≠1 := by
        intro h
        apply hk1
        have h' := (div_eq_iff hk0).mp h
        simpa only [one_mul] using h'.symm
      have hd : 1+k≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hk1
      have hratio : 1/(1+1/k)=k/(1+k) := by
        have h : 1+1/k=(1+k)/k := by
          rw [add_div,div_self hk0,add_comm]
        rw [h,one_div_div]
      unfold correctedMultiplierKernel correctedSplitDensity R
      rw [if_neg (div_ne_zero one_ne_zero hk0),if_neg hki,if_neg hki,sub_zero,hratio]
      change (s+1+kernelJ χ (k/(1+k)))*F k=_
      ring
  have hcut : (∑ k ∈ S, R k)=fourthJoint χ := by
    have hP : S.erase 1=P := by
      ext k
      simp [S,P,nonzeroK,puncturedK,and_comm]
    have h1 : (1 : K)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero⟩
    rw [← Finset.sum_erase_add S R h1,hP]
    have hR : R 1=0 := by simp [R,F,add_self_charTwo,hχ0]
    rw [hR,add_zero]
    rfl
  change (∑ k ∈ S, correctedMultiplierKernel χ (1/k)*F k)=
    (s+1)*(∑ k ∈ S, F k)+fourthJoint χ
  rw [Finset.sum_congr rfl hpoint,Finset.sum_add_distrib,← Finset.mul_sum,hcut]

/-- The actual weighted fourth moment V1 of §82. This combines
the full all-frequency Fourier expansion, the corrected split
multiplier, exact orthogonality and the two cubic Jacobi sums.
No cubic extension or unproved fourth-moment identity remains
as a hypothesis. -/
theorem weightedRefinementMoment_fourth (ψ ε χ : K → ℂ)
    (η ηi : I → K → ℂ) (e : I)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ r, IsInverseCharacterPair (η r) (ηi r))
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ r : I, η r a*ηi r b)=if a=b then (Fintype.card K : ℂ)-1 else 0)
    (htriv : ∀ k : K, k≠0 → η e k=1)
    (hsum : ∀ r, r≠e → (∑ x : K, η r x)=0)
    (hsumi : ∀ r, r≠e → (∑ x : K, ηi r x)=0)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    weightedRefinementMoment ψ ε χ η ηi e 1=
      -gaussSumK χ ψ*((Fintype.card K : ℂ)-1) := by
  classical
  let s : ℂ := Fintype.card K
  let g := gaussSumK χ ψ
  let B := correctedMultiplierKernel χ
  let F : K → ℂ := fun k => χ (1+k)*kernelJ χ k
  let M : I → ℂ := fun r => mixedRefinementMoment ψ ε (η r) (ηi r) χ 1
  let f : I → ℂ := fun r => mellinTransform (η r) B*M r
  have hs : s-1≠0 := by
    intro h
    have hh : s=1 := sub_eq_zero.mp h
    dsimp [s] at hh
    have hc : Fintype.card K=1 := by exact_mod_cast hh
    have hlt : 1<Fintype.card K := Fintype.one_lt_card
    omega
  have hg : g^2=s := gaussSum_square_card χ ψ hχ0 hmul hcube hn
    hzero hadd hsquare hψn
  have hF : (∑ k ∈ (nonzeroK : Finset K), F k)=1-g :=
    fourthKernel_nonzero_sum χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
  have hM : ∀ r, M r=g*mellinTransform (η r) F := by
    intro r
    exact mixedRefinementMoment_fourth_mellin ψ ε (η r) (ηi r) χ hε (hη r)
      hχ0 hmul hcube hn hzero hadd hsquare hψn
  have hsumF : (∑ r : I, f r)=
      g*((s-1)*∑ k ∈ (nonzeroK : Finset K), B (1/k)*F k) := by
    unfold f
    simp_rw [hM]
    have he : (∑ r : I, mellinTransform (η r) B*(g*mellinTransform (η r) F))=
      g*(∑ r : I, mellinTransform (η r) B*mellinTransform (η r) F) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [he,mellinMoment_contraction η ηi B F hη horth]
  have hpair := correctedMultiplier_fourth_kernel χ hχ0
  change (∑ k ∈ (nonzeroK : Finset K), B (1/k)*F k)=(s+1)*
    (∑ k ∈ (nonzeroK : Finset K), F k)+fourthJoint χ at hpair
  rw [hpair,hF,fourthJoint_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn] at hsumF
  change (∑ r : I, f r)=g*((s-1)*((s+1)*(1-g)+(2*g-s-1))) at hsumF
  have htrivF (H : K → ℂ) : mellinTransform (η e) H=
      ∑ k ∈ (nonzeroK : Finset K), H k := by
    unfold mellinTransform
    apply Finset.sum_congr rfl
    intro k hk
    rw [htriv k (Finset.mem_filter.mp hk).2,one_mul]
  have hfe : f e=(s-1)^2*(g-s) := by
    unfold f
    rw [hM,htrivF B,htrivF F,hF]
    have hB := correctedMultiplier_total χ ψ hχ0 hmul hcube hn
      hzero hadd hsquare hψn
    change (∑ k ∈ (nonzeroK : Finset K), B k)=(s-1)^2 at hB
    rw [hB]
    linear_combination -(s-1)^2*hg
  have hnon : (∑ r ∈ (Finset.univ : Finset I).erase e,
      mellinMultiplier ψ (ηi r)*M r)=
        ∑ r ∈ (Finset.univ : Finset I).erase e, f r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr0 := (Finset.mem_erase.mp hr).1
    rw [correctedMultiplier_mellin χ ψ (η r) (ηi r) hχ0 hmul hcube hn
      hzero hadd hsquare hψn ω hω (hη r) (hsum r hr0) (hsumi r hr0)]
  change ((∑ r ∈ (Finset.univ : Finset I).erase e,
      mellinMultiplier ψ (ηi r)*M r)/(s-1))= -g*(s-1)
  rw [hnon]
  have hpart := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ e)
  rw [hfe,hsumF] at hpart
  apply (div_eq_iff hs).mpr
  linear_combination hpart-(s-1)^2*hg

end WeightedMoments
end ApnRigidity
