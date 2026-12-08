import ApnRigidity.FourthJacobi

open scoped BigOperators Classical

namespace ApnRigidity

section FourthJoint
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem splitCubicJacobi_square (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (t u : K) (ht : t≠1) :
    (∑ k : K, (χ ((k+1)*(k+t)*((u+1)*k+u)))^2)=
      gaussSumK χ ψ*χ ((t+1)*((u+1)*t+u))-(χ (u+1))^2 := by
  let ξ : K → ℂ := fun x => (χ x)^2
  have hz : ξ 0=0 := by simp [ξ,hχ0]
  have hm : ∀ a b, ξ (a*b)=ξ a*ξ b := by
    intro a b
    simp [ξ,hmul,mul_pow]
  have hc : ∀ a, a≠0 → ξ (a^3)=1 := by
    intro a ha
    simp [ξ,hcube a ha]
  have hnon : ∃ c : K, c≠0 ∧ ξ c≠1 := by
    obtain ⟨c,hc,hnc⟩ := hn
    refine ⟨c,hc,?_⟩
    intro h
    change (χ c)^2=1 at h
    apply hnc
    have hh := character_four_eq χ hχ0 hmul hcube c
    linear_combination -hh+((χ c)^2+1)*h
  have h := splitCubicJacobi ξ ψ hz hm hc hnon hzero hadd hsquare hψn t u ht
  change _=gaussSumK (fun x => (χ x)^2) ψ*((χ ((t+1)*((u+1)*t+u)))^2)^2-
    (χ (u+1))^2 at h
  rw [gaussSum_square_character χ ψ hmul hsquare,← pow_mul,
    character_four_eq χ hχ0 hmul hcube] at h
  exact h

theorem punctured_character_sum (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) :
    (∑ t ∈ (puncturedK : Finset K), χ t)= -1 := by
  obtain ⟨c,hc,hnc⟩ := hn
  unfold puncturedK
  rw [sum_remove_zero_one,multiplicative_sum_zero χ hmul c hc hnc,
    hχ0,cubic_character_one χ hcube]
  ring

theorem punctured_jacobi_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    (∑ t ∈ (puncturedK : Finset K), χ (t*(t+1)))=gaussSumK χ ψ := by
  unfold puncturedK
  rw [sum_remove_zero_one]
  have he : (∑ t : K, χ (t*(t+1)))=∑ t : K, χ (t^2+t) := by
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    ring
  rw [he,artinSchreier_character_gauss χ ψ hmul hn hzero hadd hsquare hψn]
  simp [add_self_charTwo,hχ0]

/-- The second cubic integration in §82, after normalizing the
third linear form. The affine infinity term is exactly -1. -/
theorem splitCubicJacobi_monic (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (x : K) (hx : x≠1) :
    (∑ u : K, χ (u*(u+1)*(u+x)))=
      gaussSumK χ ψ*(χ (x*(x+1)))^2-1 := by
  classical
  let v := x/(1+x)
  have hd : 1+x≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hx
  have hv : v+1=1/(1+x) := by
    dsimp [v]
    field_simp [hd]
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    linear_combination x*htwo
  have hv0 : v+1≠0 := by rw [hv]; exact div_ne_zero one_ne_zero hd
  have hχv : χ (v+1)≠0 := by
    intro h
    have hh := character_value_cube χ hmul hcube (v+1) hv0
    rw [h] at hh
    norm_num at hh
  have he := splitCubicJacobi χ ψ hχ0 hmul hcube hn
    hzero hadd hsquare hψn (0 : K) v zero_ne_one
  simp only [add_zero,mul_zero,zero_add,one_mul] at he
  have hh : ∀ u : K, (v+1)*u+v=(v+1)*(u+x) := by
    intro u
    rw [hv]
    dsimp [v]
    field_simp [hd] <;> ring
  have hsum : (∑ k : K, χ ((k+1)*k*((v+1)*k+v)))=
      χ (v+1)*(∑ k : K, χ (k*(k+1)*(k+x))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hh,show (k+1)*k*((v+1)*(k+x))=(v+1)*(k*(k+1)*(k+x)) by ring,hmul]
  rw [hsum] at he
  have hχ : (χ v)^2=χ (v+1)*(χ (x*(x+1)))^2 := by
    rw [hv]
    dsimp [v]
    rw [cubic_character_div χ hχ0 hmul hcube,cubic_character_div χ hχ0 hmul hcube,
      cubic_character_one χ hcube,one_mul,hmul,add_comm x 1]
    ring
  rw [hχ] at he
  apply mul_left_cancel₀ hχv
  linear_combination he

noncomputable def fourthJoint (χ : K → ℂ) : ℂ :=
  ∑ k ∈ (puncturedK : Finset K), χ (1+k)*kernelJ χ k*kernelJ χ (k/(1+k))

/-- Expand the two J kernels, restoring only the k=0 boundary.
Zero denominators are handled by the actual zero-extended
character, so coincident linear factors require no exception. -/
theorem fourthJoint_expand (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) :
    fourthJoint χ+1=
      ∑ t ∈ (puncturedK : Finset K), ∑ u ∈ (puncturedK : Finset K),
        χ (t*(t+1)*u*(u+1))*
          (∑ k : K, (χ ((k+1)*(k+t)*((u+1)*k+u)))^2) := by
  classical
  let S : Finset K := puncturedK
  let f : K → ℂ := fun k => χ (1+k)*kernelJ χ k*kernelJ χ (k/(1+k))
  have hcomp : fourthJoint χ+1=∑ k : K, f k := by
    have h0 : f 0=1 := by
      simp [f,kernelJ_zero χ hχ0 hmul hcube hn,cubic_character_one χ hcube]
    have h1 : f 1=0 := by simp [f,add_self_charTwo,hχ0]
    unfold fourthJoint puncturedK
    change (∑ k ∈ Finset.univ.filter (fun k : K => k≠0 ∧ k≠1), f k)+1=_
    rw [sum_remove_zero_one,h0,h1]
    ring
  rw [hcomp]
  have hJ : ∀ k : K, kernelJ χ k=∑ t ∈ S, χ (t*(t+1)/(t+k)) := by
    intro k
    rw [kernelJ_complete χ hχ0]
    unfold S puncturedK
    rw [sum_remove_zero_one]
    simp [hχ0,add_self_charTwo]
  unfold f
  simp_rw [hJ,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=1
  · subst k
    simp [add_self_charTwo,hχ0]
  · have hd : 1+k≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hk
    have he : u+k/(1+k)=((u+1)*k+u)/(1+k) := by
      field_simp [hd] <;> ring
    rw [he,cubic_character_div χ hχ0 hmul hcube,
      cubic_character_div χ hχ0 hmul hcube,
      cubic_character_div χ hχ0 hmul hcube,
      hmul,hmul,hmul,hmul,hmul,hmul,add_comm k 1,add_comm t k]
    rw [hmul (1+k) (k+t)]
    have h4 := character_four_eq χ hχ0 hmul hcube (1+k)
    linear_combination χ t*χ (t+1)*χ u*χ (u+1)*(χ (k+t))^2*
      (χ ((u+1)*k+u))^2*χ (1+k)*h4

/-- The full joint Jacobi sum §82(6). Both integrations are
direct finite-field substitutions; no inverse-trace distribution
or Fourier moment identity is assumed. -/
theorem fourthJoint_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    fourthJoint χ=2*gaussSumK χ ψ-(Fintype.card K : ℂ)-1 := by
  classical
  let S : Finset K := puncturedK
  let G := gaussSumK χ ψ
  let A : K → K → ℂ := fun t u => χ (t*(t+1)*u*(u+1))
  let J : K → ℂ := fun x => ∑ u : K, χ (u*(u+1)*(u+x))
  have h := fourthJoint_expand χ hχ0 hmul hcube hn
  change fourthJoint χ+1=∑ t ∈ S, ∑ u ∈ S,
    A t u*(∑ k : K, (χ ((k+1)*(k+t)*((u+1)*k+u)))^2) at h
  have he : (∑ t ∈ S, ∑ u ∈ S,
    A t u*(∑ k : K, (χ ((k+1)*(k+t)*((u+1)*k+u)))^2))=
    G*(∑ t ∈ S, χ t*J (t/(1+t)))-
      (∑ t ∈ S, χ (t*(t+1)))*(∑ u ∈ S, χ u) := by
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have ht1 := (Finset.mem_filter.mp ht).2.2
    have ht0 := (Finset.mem_filter.mp ht).2.1
    have hd : 1+t≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo ht1
    have hd' : t+1≠0 := add_one_ne_zero_charTwo ht1
    let x := t/(1+t)
    have hJ : J x=∑ u ∈ S, χ (u*(u+1)*(u+x)) := by
      unfold J S puncturedK
      rw [sum_remove_zero_one]
      simp [hχ0,add_self_charTwo]
    change _=G*(χ t*J x)-χ (t*(t+1))*(∑ u ∈ S, χ u)
    rw [hJ,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have hu1 := (Finset.mem_filter.mp hu).2.2
    have hdu := add_one_ne_zero_charTwo hu1
    rw [splitCubicJacobi_square χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn t u ht1]
    have hprod :
        t*(t+1)*u*(u+1)*((t+1)*((u+1)*t+u))=
        (t+1)^3*(t*(u*(u+1)*(u+x))) := by
      dsimp [x]
      rw [add_comm 1 t]
      field_simp [hd'] <;> ring
    have hmain : A t u*χ ((t+1)*((u+1)*t+u))=χ t*χ (u*(u+1)*(u+x)) := by
      unfold A
      rw [← hmul,hprod,hmul,hcube _ hd',one_mul,hmul]
    have hinfty : A t u*(χ (u+1))^2=χ (t*(t+1))*χ u := by
      unfold A
      rw [hmul (t*(t+1)*u) (u+1),hmul (t*(t+1)) u]
      have h3 := character_value_cube χ hmul hcube (u+1) hdu
      linear_combination χ (t*(t+1))*χ u*h3
    calc
      _=G*(A t u*χ ((t+1)*((u+1)*t+u)))-A t u*(χ (u+1))^2 := by ring
      _=_ := by rw [hmain,hinfty]
  rw [he,punctured_jacobi_sum χ ψ hχ0 hmul hn hzero hadd hsquare hψn,
    punctured_character_sum χ hχ0 hmul hcube hn] at h
  have ha : (∑ t ∈ S, χ t*J (t/(1+t)))= -G+1 := by
    have hr : (∑ t ∈ S, χ t*J (t/(1+t)))=
        ∑ t ∈ S, (fun x => χ (x/(1+x))*J x) t := by
      have hh := punctured_mobius_sum (fun x => χ (x/(1+x))*J x)
      rw [← hh]
      apply Finset.sum_congr rfl
      intro t ht
      have ht1 := (Finset.mem_filter.mp ht).2.2
      have h := ratioInvolution_sq t
      have ht' : 1+t≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo ht1
      have ht'' : t/(1+t)≠1 := by
        intro he
        have h1 := (div_eq_iff ht').mp he
        have hz : (1 : K)=0 := by linear_combination -h1
        exact one_ne_zero hz
      simp only [ratioInvolution,if_neg ht1,if_neg ht''] at h
      rw [h]
    rw [hr]
    have hpoint : ∀ x ∈ S, χ (x/(1+x))*J x=G*χ (1+x)-χ (x/(1+x)) := by
      intro x hx
      obtain ⟨hx0,hx1⟩ := (Finset.mem_filter.mp hx).2
      have hd : 1+x≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hx1
      unfold J
      rw [splitCubicJacobi_monic χ ψ hχ0 hmul hcube hn
        hzero hadd hsquare hψn x hx1,
        cubic_character_div χ hχ0 hmul hcube,hmul,add_comm x 1]
      have h3 := character_value_cube χ hmul hcube x hx0
      have h4 := character_four_eq χ hχ0 hmul hcube (1+x)
      linear_combination G*(χ (1+x))^4*h3+G*h4
    rw [Finset.sum_congr rfl hpoint,Finset.sum_sub_distrib,← Finset.mul_sum]
    have htranslate : (∑ x ∈ S, χ (1+x))= -1 := by
      unfold S puncturedK
      rw [sum_remove_zero_one]
      have ht := Equiv.sum_comp (translationEquivOC (1 : K)) χ
      obtain ⟨c,hc,hnc⟩ := hn
      have he : (∑ x : K, χ (1+x))=0 := by
        simpa only [add_comm,multiplicative_sum_zero χ hmul c hc hnc] using ht
      simp [he,cubic_character_one χ hcube,hχ0,add_self_charTwo]
    have hratio : (∑ x ∈ S, χ (x/(1+x)))= -1 :=
      (punctured_mobius_sum χ).trans (punctured_character_sum χ hχ0 hmul hcube hn)
    rw [htranslate,hratio]
    ring
  rw [ha] at h
  have hG := gaussSum_square_card χ ψ hχ0 hmul hcube hn
    hzero hadd hsquare hψn
  change G^2=(Fintype.card K : ℂ) at hG
  change fourthJoint χ=2*G-(Fintype.card K : ℂ)-1
  linear_combination h-hG

end FourthJoint
end ApnRigidity
