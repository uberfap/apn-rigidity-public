import ApnRigidity.SixthDouble

open scoped BigOperators Classical

namespace ApnRigidity

section DoubleParameters
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- These parameters avoid choosing square roots in the final
Mellin kernel. On the twice-punctured line, t=1+1/u² and
m=v/(1+v), so the Mellin frequency is k=t*m². -/
def doubleTime (u : K) : K := 1+1/u^2
def doubleM (v : K) : K := v/(1+v)
def doubleFreq (u v : K) : K := doubleTime u*(doubleM v)^2

noncomputable def doubleOrdinaryDomain (k : K) : Finset K :=
  (puncturedK : Finset K).filter (fun t => t≠k)

noncomputable def doublePairDomain (k : K) : Finset (K × K) :=
  ((puncturedK : Finset K).product (puncturedK : Finset K)).filter
    (fun p => doubleFreq p.1 p.2=k)

theorem doubleTime_add_one (u : K) :
    doubleTime u+1=1/u^2 := by
  unfold doubleTime
  rw [add_comm 1 (1/u^2),add_assoc,add_self_charTwo,add_zero]

theorem doubleTime_ratio (u : K) (hu : u≠0) :
    doubleTime u=(1+u)^2/u^2 := by
  unfold doubleTime
  rw [square_add_charTwo,one_pow,add_div,div_self (pow_ne_zero 2 hu),add_comm]

theorem doubleTime_mem (u : K) (hu : u∈(puncturedK : Finset K)) :
    doubleTime u∈(puncturedK : Finset K) := by
  obtain ⟨hu0,hu1⟩ := (Finset.mem_filter.mp hu).2
  have hd : 1+u≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hu1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  · rw [doubleTime_ratio u hu0]
    exact div_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hu0)
  · intro h
    have hh := doubleTime_add_one u
    rw [h,add_self_charTwo] at hh
    exact (div_ne_zero one_ne_zero (pow_ne_zero 2 hu0)) hh.symm

theorem doubleTime_injective : Function.Injective (doubleTime : K → K) := by
  intro u v h
  have he : 1/u^2=1/v^2 := by
    simpa only [doubleTime_add_one] using congrArg (fun x : K => x+1) h
  have hh := congrArg (fun x : K => 1/x) he
  change 1/(1/u^2)=1/(1/v^2) at hh
  rw [reciprocal_involution 1 _ (one_ne_zero : (1 : K)≠0),
    reciprocal_involution 1 _ (one_ne_zero : (1 : K)≠0)] at hh
  exact eq_of_square_eq_charTwo hh

theorem doubleTime_surj_punctured (t : K) (ht : t∈(puncturedK : Finset K)) :
    ∃ u∈(puncturedK : Finset K), doubleTime u=t := by
  obtain ⟨ht0,ht1⟩ := (Finset.mem_filter.mp ht).2
  have hd : t+1≠0 := add_one_ne_zero_charTwo ht1
  obtain ⟨u,hu⟩ := square_surjective_charTwo (1/(t+1))
  change u^2=1/(t+1) at hu
  have hu0 : u≠0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0)] at hu
    exact (div_ne_zero one_ne_zero hd) hu.symm
  have hu1 : u≠1 := by
    intro he
    rw [he,one_pow] at hu
    have hh := (eq_div_iff hd).mp hu
    apply ht0
    linear_combination hh
  refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu0,hu1⟩,?_⟩
  unfold doubleTime
  rw [hu,reciprocal_involution 1 _ one_ne_zero,add_comm t 1,← add_assoc,
    add_self_charTwo,zero_add]

theorem doubleM_mem (v : K) (hv : v∈(puncturedK : Finset K)) :
    doubleM v∈(puncturedK : Finset K) := by
  obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
  have hd : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero hv0 hd,?_⟩
  intro h
  have hh := (div_eq_iff hd).mp h
  have hz : (1 : K)=0 := by linear_combination -hh
  exact one_ne_zero hz

theorem doubleM_add_one (v : K) (hv : v≠1) :
    1+doubleM v=1/(1+v) := by
  unfold doubleM
  have hd : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  field_simp [hd]
  ring_nf <;> simp [htwo]

theorem doubleM_involution (v : K) (hv : v≠1) :
    doubleM (doubleM v)=v := by
  have hd : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv
  unfold doubleM at ⊢
  have he := doubleM_add_one v hv
  unfold doubleM at he
  rw [he]
  field_simp [hd] <;> ring

theorem doubleFreq_mem (u v : K) (hu : u∈(puncturedK : Finset K))
    (hv : v∈(puncturedK : Finset K)) :
    doubleTime u∈doubleOrdinaryDomain (doubleFreq u v) ∧ doubleFreq u v≠0 := by
  obtain ⟨ht0,ht1⟩ := (Finset.mem_filter.mp (doubleTime_mem u hu)).2
  obtain ⟨hm0,hm1⟩ := (Finset.mem_filter.mp (doubleM_mem v hv)).2
  refine ⟨Finset.mem_filter.mpr ⟨doubleTime_mem u hu,?_⟩,
    mul_ne_zero ht0 (pow_ne_zero 2 hm0)⟩
  intro h
  unfold doubleFreq at h
  have he : (doubleM v)^2=1 := by
    apply mul_left_cancel₀ ht0
    rw [mul_one,← h]
  apply hm1
  exact eq_of_square_eq_charTwo (he.trans (one_pow 2).symm)

/-- The ordinary t values are in bijection with exactly the pairs
(u,v) giving k. No multiplicity from the two square roots occurs
in characteristic two. -/
theorem doublePair_reindex (f : K → ℂ) (k : K) (hk : k≠0) :
    (∑ t ∈ doubleOrdinaryDomain k, f t)=
      ∑ p ∈ doublePairDomain k, f (doubleTime p.1) := by
  classical
  symm
  apply Finset.sum_bij (fun p _ => doubleTime p.1)
  · intro p hp
    obtain ⟨hp0,hk'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp0
    have h := (doubleFreq_mem p.1 p.2 hu hv).1
    rwa [hk'] at h
  · intro p hp q hq h
    obtain ⟨hp0,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq0,hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpu,hpv⟩ := Finset.mem_product.mp hp0
    obtain ⟨hqu,hqv⟩ := Finset.mem_product.mp hq0
    have hu := doubleTime_injective h
    have ht0 := (Finset.mem_filter.mp (doubleTime_mem p.1 hpu)).2.1
    have hm : (doubleM p.2)^2=(doubleM q.2)^2 := by
      apply mul_left_cancel₀ ht0
      unfold doubleFreq at hp' hq'
      rw [← hu] at hq'
      exact hp'.trans hq'.symm
    have hmv := eq_of_square_eq_charTwo hm
    have hv := congrArg doubleM hmv
    rw [doubleM_involution p.2 (Finset.mem_filter.mp hpv).2.2,
      doubleM_involution q.2 (Finset.mem_filter.mp hqv).2.2] at hv
    exact Prod.ext hu hv
  · intro t ht
    obtain ⟨htP,htk⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht0,ht1⟩ := (Finset.mem_filter.mp htP).2
    obtain ⟨u,hu,hu'⟩ := doubleTime_surj_punctured t htP
    obtain ⟨m,hm⟩ := square_surjective_charTwo (k/t)
    change m^2=k/t at hm
    have hm0 : m≠0 := by
      intro h
      rw [h,zero_pow (by decide : 2≠0)] at hm
      exact (div_ne_zero hk ht0) hm.symm
    have hm1 : m≠1 := by
      intro h
      rw [h,one_pow] at hm
      apply htk
      simpa only [one_mul] using (eq_div_iff ht0).mp hm
    have hmP : m∈(puncturedK : Finset K) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm0,hm1⟩
    let v := doubleM m
    have hv : v∈(puncturedK : Finset K) := doubleM_mem m hmP
    refine ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,?_⟩,hu'⟩
    change doubleFreq u v=k
    unfold doubleFreq v
    rw [hu',doubleM_involution m hm1,hm,mul_comm,div_mul_cancel₀ _ ht0]
  · intros
    rfl

/-- Rational signed contribution at the normalized (u,v) parameters.
The reciprocal substitution z=d/w removes exactly the z=d sign-zero
fibre. No quadratic sign survives this identity. -/
theorem doubleSigned_reparam (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (u v d D e : K)
    (hu : u≠0) (hd : d=1/u^2) (hD : D=d*(1+v)) (he : e=d*(u+v)) :
    (∑ z ∈ (nonzeroK : Finset K), pairSign ψ (d+z) (D*z)*
      χ (1/z)*ψ (e/z))=
      ∑ w ∈ (puncturedK : Finset K),
        χ w*(χ u)^2*ψ (w*u+phiKernel w*v) := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  let f : K → ℂ := fun z => pairSign ψ (d+z) (D*z)*χ (1/z)*ψ (e/z)
  have hd0 : d≠0 := by rw [hd]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 hu)
  change (∑ z ∈ S, f z)=_
  rw [reciprocal_scaled_nonzero_sum f d hd0]
  have hcut : (∑ w ∈ S, f (d/w))=∑ w ∈ P, f (d/w) := by
    have hP : S.erase 1=P := by
      ext w
      simp [S,P,nonzeroK,puncturedK,and_comm]
    have h1 : (1 : K)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero⟩
    have hh := Finset.sum_erase_add S (fun w : K => f (d/w)) h1
    rw [hP] at hh
    have hf1 : f (d/1)=0 := by simp [f,pairSign,add_self_charTwo]
    change (∑ w ∈ P, f (d/w))+f (d/1)=∑ w ∈ S, f (d/w) at hh
    rw [hf1,add_zero] at hh
    exact hh.symm
  rw [hcut]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
  have hw' : 1+w≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hw1
  have ha : d+d/w=d*(1+w)/w := by field_simp [hw0] <;> ring
  have ha0 : d+d/w≠0 := by rw [ha]; exact div_ne_zero (mul_ne_zero hd0 hw') hw0
  have hb : D*(d/w)/(d+d/w)^2=(1+v)*pKernel w := by
    rw [hD,ha]
    unfold pKernel
    field_simp [hd0,hw0,hw'] <;> ring
  have hc : 1/(d/w)=w*u^2 := by
    rw [hd]
    field_simp [hu,hw0] <;> ring
  have hp : e/(d/w)=(u+v)*w := by
    rw [he]
    field_simp [hd0,hw0] <;> ring
  unfold f pairSign
  rw [if_neg ha0,hb,hc,hp,hmul,pow_two u,hmul u u]
  calc
    _=χ w*(χ u)^2*(ψ ((u+v)*w)*ψ ((1+v)*pKernel w)) := by ring
    _=_ := by rw [double_phase_combine ψ hzero hadd hsquare w u v hw1]

/-- Local ordinary double-sign value at a normalized pair.
Its constant part is the third copy of the fourth-moment kernel. -/
theorem doubleCompletedAt_pair (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (u v : K) (hu : u∈(puncturedK : Finset K)) (hv : v∈(puncturedK : Finset K)) :
    doubleCompletedAt χ ψ (doubleFreq u v) (doubleTime u)=
      (Fintype.card K : ℂ)*χ ((doubleTime u+1)*(1+doubleFreq u v)/
        sixthB (doubleFreq u v) (doubleTime u))+
      gaussSumK χ ψ*(∑ w ∈ (puncturedK : Finset K),
        χ w*(χ u)^2*ψ (w*u+phiKernel w*v)) := by
  classical
  let t := doubleTime u
  let m := doubleM v
  let k := doubleFreq u v
  let d := t+1
  let r := d*(1+u)
  let D := d/(1+m)
  let e := D+r
  obtain ⟨hu0,hu1⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨ht0,ht1⟩ := (Finset.mem_filter.mp (doubleTime_mem u hu)).2
  obtain ⟨hm0,hm1⟩ := (Finset.mem_filter.mp (doubleM_mem v hv)).2
  have hd : d=1/u^2 := doubleTime_add_one u
  have hm : m^2=k/t := by
    unfold k doubleFreq
    change m^2=t*m^2/t
    rw [mul_comm t (m^2),mul_div_cancel_right₀ _ (show t≠0 from ht0)]
  have hr : r^2=d*t := by
    unfold r
    rw [mul_pow,hd,show t=(1+u)^2/u^2 from doubleTime_ratio u hu0]
    ring
  have hB : sixthB k t=(1+m)^2 := by
    unfold sixthB
    rw [← hm,square_add_charTwo,one_pow]
  have hB0 : sixthB k t≠0 := by
    rw [hB]
    exact pow_ne_zero 2 (by simpa only [add_comm] using add_one_ne_zero_charTwo hm1)
  have hD : D=d*(1+v) := by
    unfold D
    rw [show 1+m=1/(1+v) from doubleM_add_one v hv1]
    have hv' : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv1
    field_simp [hv'] <;> ring
  have he : e=d*(u+v) := by
    unfold e r
    rw [hD]
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    ring_nf <;> simp [htwo]
  have he2 : e^2=d*(1+k)/sixthB k t := by
    unfold e D
    rw [square_add_charTwo,hr,div_pow,← hB]
    exact sixth_left_argument k t ht0 hB0
  change doubleCompletedAt χ ψ k t=
    (Fintype.card K : ℂ)*χ (d*(1+k)/sixthB k t)+_
  rw [doubleCompletedAt_rational χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
    k t m r ht0 ht1 hm hm0 hm1 (by exact hr)]
  change gaussSumK χ ψ*(∑ z ∈ (nonzeroK : Finset K),
    ((quadraticRoots (d+z) (D*z)).card : ℂ)*(χ (1/z)*ψ (e/z)))=_
  rw [doubleRational_split χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn d D e,
    he2,doubleSigned_reparam χ ψ hmul hzero hadd hsquare u v d D e hu0 hd hD he]

/-- The actual double-sign remainder at a Mellin frequency. -/
noncomputable def sixthG (χ ψ : K → ℂ) (k : K) : ℂ :=
  gaussSumK χ ψ*(∑ p ∈ doublePairDomain k, ∑ w ∈ (puncturedK : Finset K),
    χ w*(χ p.1)^2*ψ (w*p.1+phiKernel w*p.2))

theorem sixthDouble_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (k : K) (hk : k≠0) :
    sixthDouble χ ψ k=(Fintype.card K : ℂ)*χ (1+k)*kernelJ χ k+
      sixthG χ ψ k+gaussSumK χ ψ-1 := by
  classical
  let S : Finset K := nonzeroK
  let T := doubleOrdinaryDomain k
  let f : K → ℂ := fun t => doubleCompletedAt χ ψ k t
  let b : K → ℂ := fun t => χ ((t+1)*(1+k)/sixthB k t)
  have hT : T=S.filter (fun t : K => t≠1 ∧ t≠k) := by
    ext t
    simp [T,S,doubleOrdinaryDomain,puncturedK,nonzeroK,and_assoc]
  have hcut : (∑ t ∈ S, f t)=∑ t ∈ T, f t := by
    rw [hT,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t≠1 ∧ t≠k
    · simp [h]
    · rw [if_neg h]
      by_cases ht1 : t=1
      · subst t
        exact doubleCompletedAt_one χ ψ hχ0 hmul hcube hn hzero hadd hψn k hk
      · have htk : t=k := by by_contra hn'; exact h ⟨ht1,hn'⟩
        subst t
        exact doubleCompletedAt_equal χ ψ hχ0 hmul hcube hn hzero hadd hψn k hk
  have hbcut : (∑ t ∈ T, b t)=∑ t ∈ S, b t := by
    rw [hT,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t≠1 ∧ t≠k
    · simp [h]
    · rw [if_neg h]
      by_cases ht1 : t=1
      · subst t
        simp [b,add_self_charTwo,hχ0]
      · have htk : t=k := by by_contra hn'; exact h ⟨ht1,hn'⟩
        subst t
        simp [b,(sixthB_zero_iff k k hk).mpr rfl,hχ0]
  rw [sixthDouble_completion χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn]
  change (∑ t ∈ S, f t)+gaussSumK χ ψ-1=_
  rw [hcut]
  change (∑ t ∈ doubleOrdinaryDomain k, f t)+gaussSumK χ ψ-1=_
  rw [doublePair_reindex f k hk]
  have hpoint : ∀ p ∈ doublePairDomain k, f (doubleTime p.1)=
      (Fintype.card K : ℂ)*b (doubleTime p.1)+gaussSumK χ ψ*
        (∑ w ∈ (puncturedK : Finset K), χ w*(χ p.1)^2*
          ψ (w*p.1+phiKernel w*p.2)) := by
    intro p hp
    obtain ⟨hp0,hfreq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp0
    have he := doubleCompletedAt_pair χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
      p.1 p.2 hu hv
    rw [hfreq] at he
    exact he
  rw [Finset.sum_congr rfl hpoint,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum]
  have hb : (∑ p ∈ doublePairDomain k, b (doubleTime p.1))=χ (1+k)*kernelJ χ k := by
    rw [← doublePair_reindex b k hk]
    change (∑ t ∈ T, b t)=_
    rw [hbcut]
    exact sixth_kernel_sum χ hχ0 hmul k
  rw [hb]
  unfold sixthG
  ring

end DoubleParameters
end ApnRigidity
