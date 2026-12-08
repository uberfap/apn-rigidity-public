import ApnRigidity.SixthParameters

open scoped BigOperators Classical

namespace ApnRigidity

section SixthKernel
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem doubleFreq_square_ratio (u v : K) (hu : u≠0) (hv : v≠1) :
    doubleFreq u v=(((1+u)*v)/(u*(1+v)))^2 := by
  unfold doubleFreq doubleM
  rw [doubleTime_ratio u hu,← div_pow,← mul_pow]
  congr 1
  rw [div_mul_div_comm]

theorem doubleFreq_one_iff (u v : K) (hu : u∈(puncturedK : Finset K))
    (hv : v∈(puncturedK : Finset K)) : doubleFreq u v=1 ↔ u=v := by
  obtain ⟨hu0,hu1⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
  have hv' : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv1
  have hd : u*(1+v)≠0 := mul_ne_zero hu0 hv'
  rw [doubleFreq_square_ratio u v hu0 hv1]
  constructor
  · intro h
    have hh := eq_of_square_eq_charTwo (h.trans (one_pow 2).symm)
    have h' := (div_eq_iff hd).mp hh
    linear_combination -h'
  · rintro rfl
    rw [mul_comm (1+u) u,div_self (mul_ne_zero hu0
      (by simpa only [add_comm] using add_one_ne_zero_charTwo hu1)),one_pow]

theorem doubleFreq_J_argument (u v : K) (hu : u∈(puncturedK : Finset K))
    (hv : v∈(puncturedK : Finset K)) (hne : u≠v) :
    doubleFreq u v/(1+doubleFreq u v)=(v*(1+u)/(u+v))^2 := by
  obtain ⟨hu0,hu1⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
  have hv' : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv1
  have huv : u+v≠0 := add_ne_zero_of_ne_charTwo hne
  let a := ((1+u)*v)/(u*(1+v))
  have ha : 1+a=(u+v)/(u*(1+v)) := by
    unfold a
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    field_simp [hu0,hv']
    ring_nf <;> simp [htwo]
  rw [doubleFreq_square_ratio u v hu0 hv1]
  change a^2/(1+a^2)=_
  rw [← show (1+a)^2=1+a^2 by rw [square_add_charTwo,one_pow],← div_pow,ha]
  congr 1
  unfold a
  field_simp [hu0,hv',huv] <;> ring

/-- All Mellin-frequency sums of G are simply sums over the
punctured product. This lemma retains an arbitrary multiplier H. -/
theorem sixthG_contract (χ ψ H : K → ℂ) :
    (∑ k ∈ (nonzeroK : Finset K), H k*sixthG χ ψ k)=
      gaussSumK χ ψ*(∑ u ∈ (puncturedK : Finset K), ∑ v ∈ (puncturedK : Finset K),
        H (doubleFreq u v)*(∑ w ∈ (puncturedK : Finset K),
          χ w*(χ u)^2*ψ (w*u+phiKernel w*v))) := by
  classical
  let P : Finset K := puncturedK
  let S : Finset K := nonzeroK
  let W : K × K → ℂ := fun p => ∑ w ∈ P, χ w*(χ p.1)^2*
    ψ (w*p.1+phiKernel w*p.2)
  let f : K × K → K := fun p => doubleFreq p.1 p.2
  have hmap (p : K × K) (hp : p∈P.product P) : f p∈S := by
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(doubleFreq_mem p.1 p.2 hu hv).2⟩
  have hsum : (∑ p ∈ P.product P, H (f p)*W p)=
      ∑ k ∈ S, ∑ p ∈ doublePairDomain k, H k*W p := by
    have he := Finset.sum_fiberwise_of_maps_to hmap (fun p => H (f p)*W p)
    rw [← he]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    change f p=k at hh
    rw [hh]
  change (∑ k ∈ S, H k*sixthG χ ψ k)=
    gaussSumK χ ψ*(∑ u ∈ P, ∑ v ∈ P, H (doubleFreq u v)*W (u,v))
  have hp : (∑ p ∈ P.product P, H (f p)*W p)=
      ∑ u ∈ P, ∑ v ∈ P, H (doubleFreq u v)*W (u,v) :=
    Finset.sum_product P P (fun p => H (f p)*W p)
  rw [← hp,hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold sixthG
  change H k*(gaussSumK χ ψ*(∑ p ∈ doublePairDomain k, W p))=_
  rw [← Finset.mul_sum]
  ring

theorem sixthG_one_diagonal (χ ψ : K → ℂ) :
    sixthG χ ψ 1=gaussSumK χ ψ*(∑ u ∈ (puncturedK : Finset K),
      ∑ w ∈ (puncturedK : Finset K), χ w*(χ u)^2*ψ (w*u+phiKernel w*u)) := by
  classical
  unfold sixthG
  congr 1
  symm
  apply Finset.sum_bij (fun u _ => (u,u))
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hu⟩,
      (doubleFreq_one_iff u u hu hu).mpr rfl⟩
  · intro u _ v _ h
    exact congrArg Prod.fst h
  · intro p hp
    obtain ⟨hp0,hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp0
    have hh := (doubleFreq_one_iff p.1 p.2 hu hv).mp hp1
    exact ⟨p.1,hu,Prod.ext rfl hh⟩
  · intros
    rfl

theorem punctured_square_character_sum (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) :
    (∑ u ∈ (puncturedK : Finset K), (χ u)^2)= -1 := by
  obtain ⟨c,hc,hnc⟩ := hn
  unfold puncturedK
  rw [sum_remove_zero_one,cubic_character_square_sum_zero χ hmul hcube c hc hnc,
    hχ0,cubic_character_one χ hcube]
  norm_num

theorem punctured_square_gauss_at (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hsquare : ∀ x, ψ (x^2)=ψ x) (a : K) :
    (∑ u ∈ (puncturedK : Finset K), (χ u)^2*ψ (a*u))=
      gaussSumK χ ψ*χ a-ψ a := by
  unfold puncturedK
  rw [sum_remove_zero_one,gaussSum_scaled_square χ ψ hχ0 hmul hcube hn hzero hsquare]
  simp [hχ0,cubic_character_one χ hcube,hzero]
  ring

theorem punctured_additive_at (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) (a : K) (ha : a≠0) :
    (∑ v ∈ (puncturedK : Finset K), ψ (a*v))= -1-ψ a := by
  unfold puncturedK
  rw [sum_remove_zero_one,additive_sum_zero_scaled ψ hadd hn a ha,
    mul_zero,mul_one,hzero,zero_sub]

theorem phiKernel_phase (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (w : K) (hw : w≠1) :
    ψ (phiKernel w)=ψ w := by
  rw [phiKernel_add_p w hw,hadd,pKernel_phase_one ψ hzero hadd hsquare w hw,mul_one]

theorem sixthG_one_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    sixthG χ ψ 1=gaussSumK χ ψ-(Fintype.card K : ℂ) := by
  classical
  let P : Finset K := puncturedK
  let g := gaussSumK χ ψ
  rw [sixthG_one_diagonal,Finset.sum_comm]
  have he : (∑ w ∈ P, ∑ u ∈ P, χ w*(χ u)^2*ψ (w*u+phiKernel w*u))=
      ∑ w ∈ P, χ w*(g*χ (pKernel w)-1) := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw1 := (Finset.mem_filter.mp hw).2.2
    have hphase : w+phiKernel w=pKernel w := by
      rw [phiKernel_add_p w hw1,← add_assoc,add_self_charTwo,zero_add]
    have hsum : (∑ u ∈ P, χ w*(χ u)^2*ψ (w*u+phiKernel w*u))=
        χ w*(∑ u ∈ P, (χ u)^2*ψ (pKernel w*u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← add_mul,hphase]
      ring
    rw [hsum,punctured_square_gauss_at χ ψ hχ0 hmul hcube hn hzero hsquare,
      pKernel_phase_one ψ hzero hadd hsquare w hw1]
  rw [he]
  have hpair : (∑ w ∈ P, χ w*χ (pKernel w))= -1 := by
    have hh : (∑ w ∈ P, χ w*χ (pKernel w))=
        ∑ w ∈ P, (χ (w/(1+w)))^2 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← hmul,show w*pKernel w=(w/(1+w))^2 by rw [div_pow]; unfold pKernel; ring,
        pow_two (w/(1+w)),hmul,← pow_two]
    rw [hh,punctured_mobius_sum (fun w : K => (χ w)^2),
      punctured_square_character_sum χ hχ0 hmul hcube hn]
  have hsum : (∑ w ∈ P, χ w*(g*χ (pKernel w)-1))=
      g*(∑ w ∈ P, χ w*χ (pKernel w))-(∑ w ∈ P, χ w) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hsum,hpair,punctured_character_sum χ hχ0 hmul hcube hn]
  have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
  change g^2=(Fintype.card K : ℂ) at hg
  change g*(g*(-1)-(-1))=_
  linear_combination -hg

/-- The sum over all nonzero frequencies is determined by the two
independent punctured sums, without any restriction on u=v. -/
theorem sixthG_total_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ k ∈ (nonzeroK : Finset K), sixthG χ ψ k)=
      gaussSumK χ ψ*(1-gaussSumK χ ψ)*(gaussSumK χ ψ-2) := by
  classical
  let P : Finset K := puncturedK
  let g := gaussSumK χ ψ
  have hc := sixthG_contract χ ψ (fun _ => 1)
  simp only [one_mul] at hc
  rw [hc]
  have hswap : (∑ u ∈ P, ∑ v ∈ P, ∑ w ∈ P,
      χ w*(χ u)^2*ψ (w*u+phiKernel w*v))=
      ∑ w ∈ P, χ w*(g*χ w-ψ w)*(-1-ψ w) := by
    have hcomm : (∑ u ∈ P, ∑ v ∈ P, ∑ w ∈ P,
      χ w*(χ u)^2*ψ (w*u+phiKernel w*v))=
      ∑ w ∈ P, ∑ u ∈ P, ∑ v ∈ P,
        χ w*(χ u)^2*ψ (w*u+phiKernel w*v) := by
      calc
        _=∑ u ∈ P, ∑ w ∈ P, ∑ v ∈ P,
          χ w*(χ u)^2*ψ (w*u+phiKernel w*v) := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
        _=_ := Finset.sum_comm
    rw [hcomm]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
    have hphi : phiKernel w≠0 := by
      unfold phiKernel
      exact div_ne_zero (pow_ne_zero 3 hw0)
        (pow_ne_zero 2 (by simpa only [add_comm] using add_one_ne_zero_charTwo hw1))
    have hprod : (∑ u ∈ P, ∑ v ∈ P, χ w*(χ u)^2*ψ (w*u+phiKernel w*v))=
        χ w*(∑ u ∈ P, (χ u)^2*ψ (w*u))*(∑ v ∈ P, ψ (phiKernel w*v)) := by
      symm
      have hf : χ w*(∑ u ∈ P, (χ u)^2*ψ (w*u)) =
          ∑ u ∈ P, χ w*((χ u)^2*ψ (w*u)) := Finset.mul_sum _ _ _
      calc
        _=(∑ u ∈ P, χ w*((χ u)^2*ψ (w*u)))*(∑ v ∈ P, ψ (phiKernel w*v)) := by rw [hf]
        _=_ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          rw [hadd]
          ring
    rw [hprod,punctured_square_gauss_at χ ψ hχ0 hmul hcube hn hzero hsquare,
      punctured_additive_at ψ hzero hadd hψn _ hphi,
      phiKernel_phase ψ hzero hadd hsquare w hw1]
  change g*(∑ u ∈ P, ∑ v ∈ P, ∑ w ∈ P, χ w*(χ u)^2*
    ψ (w*u+phiKernel w*v))=_
  rw [hswap]
  have he : (∑ w ∈ P, χ w*(g*χ w-ψ w)*(-1-ψ w))=
      -g*(∑ w ∈ P, (χ w)^2)-g*(∑ w ∈ P, (χ w)^2*ψ w)+
        (∑ w ∈ P, χ w*ψ w)+(∑ w ∈ P, χ w) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have hp : (ψ w)^2=1 := by rw [pow_two,← hadd,add_self_charTwo,hzero]
    linear_combination χ w*hp
  rw [he,punctured_square_character_sum χ hχ0 hmul hcube hn,
    punctured_gauss χ ψ hχ0 hmul hcube hzero hadd hsquare ω hω,
    punctured_character_sum χ hχ0 hmul hcube hn]
  have htw := punctured_square_gauss_at χ ψ hχ0 hmul hcube hn hzero hsquare (1 : K)
  rw [cubic_character_one χ hcube,additive_character_one ψ hzero hadd hsquare ω hω,
    mul_one] at htw
  simp only [one_mul] at htw
  rw [htw]
  change g*(-g*(-1)-g*(g-1)+(g-1)+(-1))=g*(1-g)*(g-2)
  ring

theorem kernelJ_square_of_character_laws (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (k : K) :
    kernelJ χ (k^2)=kernelJ χ k := by
  by_cases hk : k=0
  · simp [hk]
  · rw [kernelJ_ordinaryKl χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω
      (k^2) (pow_ne_zero 2 hk),
      kernelJ_ordinaryKl χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω k hk,
      hsquare,show (k^2)^3*(k^2+1)=(k^3*(k+1))^2 by
        rw [mul_pow,square_add_charTwo,one_pow]; ring,
      ordinaryKl_square ψ hsquare]

/-- The uncompleted correlation after contracting G against J. -/
noncomputable def sixthRawCorrelation (χ ψ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ u ∈ (puncturedK : Finset K),
    ∑ v ∈ (puncturedK : Finset K), if u=v then 0 else
      χ w*(χ u)^2*kernelJ χ (v*(1+u)/(u+v))*ψ (w*u+phiKernel w*v)

theorem sixthG_weighted_kernel (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ k ∈ (puncturedK : Finset K), kernelJ χ (k/(1+k))*sixthG χ ψ k)=
      gaussSumK χ ψ*sixthRawCorrelation χ ψ := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  let H : K → ℂ := fun k => if k=1 then 0 else kernelJ χ (k/(1+k))
  have hP : S.filter (fun k : K => k≠1)=P := by
    ext k
    simp [S,P,nonzeroK,puncturedK,and_assoc]
  have hc : (∑ k ∈ P, kernelJ χ (k/(1+k))*sixthG χ ψ k)=
      ∑ k ∈ S, H k*sixthG χ ψ k := by
    rw [← hP,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k=1 <;> simp [H,h]
  rw [hc,sixthG_contract χ ψ H]
  congr 1
  have he : (∑ u ∈ P, ∑ v ∈ P, H (doubleFreq u v)*
      (∑ w ∈ P, χ w*(χ u)^2*ψ (w*u+phiKernel w*v)))=
      ∑ u ∈ P, ∑ v ∈ P, ∑ w ∈ P, if u=v then 0 else
        χ w*(χ u)^2*kernelJ χ (v*(1+u)/(u+v))*ψ (w*u+phiKernel w*v) := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    unfold H
    by_cases h : u=v
    · rw [(doubleFreq_one_iff u v hu hv).mpr h,if_pos rfl,if_pos h,zero_mul]
    · rw [if_neg (fun he => h ((doubleFreq_one_iff u v hu hv).mp he)),if_neg h,
        doubleFreq_J_argument u v hu hv h,
        kernelJ_square_of_character_laws χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω]
      ring
  change _=sixthRawCorrelation χ ψ
  rw [he]
  unfold sixthRawCorrelation
  calc
    _=∑ u ∈ P, ∑ w ∈ P, ∑ v ∈ P, if u=v then 0 else
        χ w*(χ u)^2*kernelJ χ (v*(1+u)/(u+v))*ψ (w*u+phiKernel w*v) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

end SixthKernel
end ApnRigidity
