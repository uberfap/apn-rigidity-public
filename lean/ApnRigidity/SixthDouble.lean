import ApnRigidity.SixthSigns

open scoped BigOperators Classical

namespace ApnRigidity

section DoubleSigns
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

def doubleCoefficient (k t a : K) : K :=
  1/a^2+(k/t)/(a+t+1)^2

noncomputable def doubleCompletedAt (χ ψ : K → ℂ) (k t : K) : ℂ :=
  ∑ b : K, ∑ a : K,
    pairSign ψ a b*pairSign ψ (a+t+1) (k*b/t)*
      χ (sixthB k t*b+sixthC a t)

/-- The double-sign boundary removes precisely a=0 and a=t+1.
This computation also holds when these two exclusions coincide. -/
theorem double_boundary_at (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) (hzero : ψ 0=1) (k t : K) :
    (∑ a : K, pairSign ψ a 0*pairSign ψ (a+t+1) (k*0/t)*
      χ (sixthB k t*0+sixthC a t))=
      -χ ((t+1)*t)-χ (t+1) := by
  classical
  by_cases ht : t=1
  · subst t
    simp [sixthC,add_self_charTwo,hχ0]
  · let d := t+1
    have hd : d≠0 := add_one_ne_zero_charTwo ht
    let f : K → ℂ := fun a => χ (d*(a+t))
    have hsum : (∑ a : K, f a)=0 := by
      unfold f
      simp_rw [mul_add d]
      exact affine_character_sum_zero χ hmul hn d (d*t) hd
    have hd1 : f d=χ d := by
      unfold f
      have h : d+t=1 := by
        dsimp [d]
        rw [add_comm t 1,add_assoc,add_self_charTwo,add_zero]
      rw [h,mul_one]
    have he : (∑ a : K, pairSign ψ a 0*pairSign ψ (a+t+1) (k*0/t)*
      χ (sixthB k t*0+sixthC a t))=
      ∑ a : K, (f a-(if a=0 then f 0 else 0)-(if a=d then f d else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      have hda : a+t+1=a+d := by dsimp [d]; ring
      by_cases ha : a=0
      · subst a
        simp [pairSign,hda,hd,Ne.symm hd]
      · by_cases had : a=d
        · subst a
          simp [pairSign,hda,hd,add_self_charTwo,hzero]
        · have hne : a+d≠0 := add_ne_zero_of_ne_charTwo had
          simp [pairSign,hda,ha,had,hne,hzero,sixthC,f,d]
    rw [he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hsum]
    simp [f,hd1]
    rfl

/-- Completing b to the full field contributes the two already
evaluated cubic boundary sums, hence exactly g-1. -/
theorem sixthDouble_completion (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) (k : K) :
    sixthDouble χ ψ k=
      (∑ t ∈ (nonzeroK : Finset K), doubleCompletedAt χ ψ k t)+gaussSumK χ ψ-1 := by
  classical
  unfold sixthDouble
  have he : (∑ t ∈ (nonzeroK : Finset K), ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
      pairSign ψ a b*pairSign ψ (a+t+1) (k*b/t)*χ (sixthB k t*b+sixthC a t))=
      ∑ t ∈ (nonzeroK : Finset K), (doubleCompletedAt χ ψ k t+
        χ ((t+1)*t)+χ (t+1)) := by
    apply Finset.sum_congr rfl
    intro t _
    change (∑ b ∈ Finset.univ.filter (fun b : K => b≠0), _)=_
    rw [nonzero_sum_complete,double_boundary_at χ ψ hχ0 hmul hn hzero]
    unfold doubleCompletedAt
    ring
  rw [he,Finset.sum_add_distrib,Finset.sum_add_distrib,
    sixth_boundary_left_sum χ ψ hχ0 hmul hn hzero hadd hsquare hψn,
    sixth_boundary_right_sum χ hχ0 hmul hcube hn]
  ring

/-- Integrate b first in the completed double sign. No division by
a or a+t+1 is used on their excluded fibres. -/
theorem doubleCompletedAt_integrate (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψn : ∃ t, ψ t≠1) (k t : K) :
    doubleCompletedAt χ ψ k t=
      ∑ a : K, if a=0 ∨ a+t+1=0 then 0 else
        if sixthB k t=0 then χ (sixthC a t)*
          (if doubleCoefficient k t a=0 then (Fintype.card K : ℂ) else 0)
        else gaussSumK χ ψ*(χ (doubleCoefficient k t a/sixthB k t))^2*
          ψ (doubleCoefficient k t a*sixthC a t/sixthB k t) := by
  classical
  unfold doubleCompletedAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a=0 ∨ a+t+1=0
  · rcases ha with ha | ha
    · simp [pairSign,ha]
    · simp [pairSign,ha]
  · rw [if_neg ha]
    have ha0 : a≠0 := fun h => ha (Or.inl h)
    have ha1 : a+t+1≠0 := fun h => ha (Or.inr h)
    have he : (∑ b : K, pairSign ψ a b*pairSign ψ (a+t+1) (k*b/t)*
        χ (sixthB k t*b+sixthC a t))=
        ∑ b : K, χ (sixthB k t*b+sixthC a t)*ψ (doubleCoefficient k t a*b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pairSign,pairSign,if_neg ha0,if_neg ha1,← hadd]
      have hp : b/a^2+(k*b/t)/(a+t+1)^2=doubleCoefficient k t a*b := by
        unfold doubleCoefficient
        ring
      rw [hp,mul_comm]
    rw [he,affine_cubic_gauss χ ψ hχ0 hmul hcube hn hzero hadd hψn]

/-- Character to the fourth power collapses even at zero. -/
theorem double_character_recip_square (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1) (z : K) :
    (χ (1/z^2))^2=χ (1/z) := by
  rw [show (1 : K)/z^2=(1/z)^2 by ring,pow_two (1/z),hmul,
    ← pow_two,← pow_mul]
  exact character_four_eq χ hχ0 hmul hcube (1/z)

/-- The exceptional t=k fibre vanishes: at t=k=1 the character
argument is zero, otherwise its nonzero additive frequency sums
to zero. -/
theorem doubleCompletedAt_equal (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψn : ∃ t, ψ t≠1) (k : K) (hk : k≠0) :
    doubleCompletedAt χ ψ k k=0 := by
  classical
  rw [doubleCompletedAt_integrate χ ψ hχ0 hmul hcube hn hzero hadd hψn]
  have hB := (sixthB_zero_iff k k hk).mpr rfl
  simp only [hB,if_pos rfl]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a=0 ∨ a+k+1=0
  · simp [ha]
  · rw [if_neg ha]
    by_cases hk1 : k=1
    · subst k
      simp [sixthC,add_self_charTwo,hχ0]
    · have ha0 : a≠0 := fun h => ha (Or.inl h)
      have ha1 : a+k+1≠0 := fun h => ha (Or.inr h)
      have hd : k+1≠0 := add_one_ne_zero_charTwo hk1
      have hF : doubleCoefficient k k a≠0 := by
        unfold doubleCoefficient
        rw [div_self hk,show (1 : K)/a^2=(1/a)^2 by rw [div_pow,one_pow],
          show (1 : K)/(a+k+1)^2=(1/(a+k+1))^2 by rw [div_pow,one_pow],← square_add_charTwo,show
          1/a+1/(a+k+1)=(k+1)/(a*(a+k+1)) by
            have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
            field_simp [ha0,ha1]
            ring_nf <;> simp [htwo]]
        exact pow_ne_zero 2 (div_ne_zero hd (mul_ne_zero ha0 ha1))
      simp [hB,hF]

/-- The other exceptional t=1 fibre has complete reciprocal
character sum zero. -/
theorem doubleCompletedAt_one (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψn : ∃ t, ψ t≠1) (k : K) (hk : k≠0) :
    doubleCompletedAt χ ψ k 1=0 := by
  classical
  by_cases hk1 : k=1
  · subst k
    exact doubleCompletedAt_equal χ ψ hχ0 hmul hcube hn hzero hadd hψn 1 one_ne_zero
  · rw [doubleCompletedAt_integrate χ ψ hχ0 hmul hcube hn hzero hadd hψn]
    have hB : sixthB k 1≠0 := by
      intro h
      exact hk1 ((sixthB_zero_iff k 1 one_ne_zero).mp h).symm
    have he : ∀ a : K, a+1+1=a := by
      intro a
      rw [add_assoc,add_self_charTwo,add_zero]
    have hF : ∀ a : K, a≠0 →
        doubleCoefficient k 1 a/sixthB k 1=1/a^2 := by
      intro a ha
      unfold doubleCoefficient sixthB
      rw [div_one,he]
      have hb : 1+k≠0 := by simpa [sixthB] using hB
      field_simp [ha,hb] <;> ring
    have hsum : (∑ a : K, if a=0 ∨ a+1+1=0 then 0 else
        if sixthB k 1=0 then χ (sixthC a 1)*
          (if doubleCoefficient k 1 a=0 then (Fintype.card K : ℂ) else 0)
        else gaussSumK χ ψ*(χ (doubleCoefficient k 1 a/sixthB k 1))^2*
          ψ (doubleCoefficient k 1 a*sixthC a 1/sixthB k 1))=
        gaussSumK χ ψ*(∑ a ∈ (nonzeroK : Finset K), χ (1/a)) := by
      rw [Finset.mul_sum,nonzeroK,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a=0
      · simp [ha,he]
      · simp only [he,or_self,if_neg ha,if_neg hB]
        rw [hF a ha,double_character_recip_square χ hχ0 hmul hcube]
        simp [sixthC,add_self_charTwo,hzero,ha]
    rw [hsum]
    unfold nonzeroK
    rw [reciprocal_nonzero_sum,nonzero_sum_complete]
    obtain ⟨c,hc,hnc⟩ := hn
    rw [multiplicative_sum_zero χ hmul c hc hnc,hχ0,sub_self,mul_zero]

/-- The rational map appearing in the ordinary double sign. -/
def doubleRational (d D a : K) : K := a*(a+d)/(a+D)
noncomputable def doubleRationalDomain (d D : K) : Finset K :=
  Finset.univ.filter (fun a => a≠0 ∧ a≠d ∧ a≠D)

theorem doubleRational_ne_zero (d D a : K) (ha : a∈doubleRationalDomain d D) :
    doubleRational d D a≠0 := by
  obtain ⟨ha0,had,haD⟩ := (Finset.mem_filter.mp ha).2
  exact div_ne_zero (mul_ne_zero ha0 (add_ne_zero_of_ne_charTwo had))
    (add_ne_zero_of_ne_charTwo haD)

/-- Exact rational fibre, including z=d, where the quadratic
becomes inseparable. None of its roots is an excluded a. -/
theorem doubleRational_fiber (d D z : K) (hd : d≠0) (hD : D≠0)
    (hneq : d≠D) (hz : z≠0) :
    (doubleRationalDomain d D).filter (fun a => doubleRational d D a=z)=
      quadraticRoots (d+z) (D*z) := by
  classical
  ext a
  simp only [doubleRationalDomain,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_quadraticRoots]
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  constructor
  · rintro ⟨⟨ha0,had,haD⟩,he⟩
    have h := (div_eq_iff (add_ne_zero_of_ne_charTwo haD)).mp he
    linear_combination h+z*a*htwo
  · intro h
    have ha0 : a≠0 := by
      intro he
      subst a
      simp at h
      exact h.elim hD hz
    have had : a≠d := by
      intro he
      subst a
      apply hneq
      apply mul_right_cancel₀ hz
      linear_combination h-d^2*htwo
    have haD : a≠D := by
      intro he
      subst a
      have hp : D*(D+d)=0 := by linear_combination h
      exact (mul_ne_zero hD (add_ne_zero_of_ne_charTwo hneq.symm)) hp
    refine ⟨⟨ha0,had,haD⟩,?_⟩
    unfold doubleRational
    apply (div_eq_iff (add_ne_zero_of_ne_charTwo haD)).mpr
    linear_combination h-z*a*htwo

theorem doubleRational_weighted (f : K → ℂ) (d D : K)
    (hd : d≠0) (hD : D≠0) (hneq : d≠D) :
    (∑ a ∈ doubleRationalDomain d D, f (doubleRational d D a))=
      ∑ z ∈ (nonzeroK : Finset K), ((quadraticRoots (d+z) (D*z)).card : ℂ)*f z := by
  classical
  have he := Finset.sum_fiberwise_of_maps_to
    (fun a (ha : a∈doubleRationalDomain d D) =>
      (show doubleRational d D a∈(nonzeroK : Finset K) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,doubleRational_ne_zero d D a ha⟩))
    (fun a : K => f (doubleRational d D a))
  rw [← he]
  apply Finset.sum_congr rfl
  intro z hz
  have hz0 := (Finset.mem_filter.mp hz).2
  have hf := doubleRational_fiber d D z hd hD hneq hz0
  have hsum : (∑ a ∈ (doubleRationalDomain d D).filter
      (fun a => doubleRational d D a=z), f (doubleRational d D a))=
      ∑ a ∈ (doubleRationalDomain d D).filter
        (fun a => doubleRational d D a=z), f z := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [hsum,hf,Finset.sum_const,nsmul_eq_mul]

/-- The trace of da/z² equals that of D/z on the rational fibre.
This is the Artin--Schreier coboundary used in the ordinary
completed double-sign integral. -/
theorem doubleRational_phase (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (d D a z : K) (hz : z≠0)
    (h : a^2+(d+z)*a=D*z) :
    ψ (d*a/z^2)=ψ (D/z) := by
  have he : d*a/z^2=(a/z)^2+a/z+D/z := by
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    field_simp [hz]
    linear_combination h-(a^2+z*a)*htwo
  rw [he,hadd,hadd,hsquare,← hadd,add_self_charTwo,hzero,one_mul]

/-- The normalized rational denominator in the double sign. -/
theorem doubleRational_coefficient (d m a : K)
    (hm : m≠1) (ha : a≠0) (had : a+d≠0) :
    (1/a+m/(a+d))/(1+m)=
      (a+d/(1+m))/(a*(a+d)) := by
  have hm' : 1+m≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hm
  field_simp [hm',ha,had] <;> ring

/-- The remaining sign combines with the linear phase without
introducing a square root of v(v+1): p(w) itself is AS-exact. -/
theorem pKernel_as (w : K) (hw : w≠1) :
    pKernel w=(w/(1+w))^2+w/(1+w) := by
  have hd : 1+w≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hw
  unfold pKernel
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  field_simp [hd]
  ring_nf <;> simp [htwo]

theorem pKernel_phase_one (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (w : K) (hw : w≠1) :
    ψ (pKernel w)=1 := by
  rw [pKernel_as w hw,hadd,hsquare,← hadd,add_self_charTwo,hzero]

theorem double_phase_combine (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (w u v : K) (hw : w≠1) :
    ψ ((u+v)*w)*ψ ((1+v)*pKernel w)=ψ (w*u+phiKernel w*v) := by
  rw [add_mul (1 : K),one_mul,hadd,pKernel_phase_one ψ hzero hadd hsquare w hw,
    one_mul,← hadd,phiKernel_add_p w hw]
  congr 1
  ring

end DoubleSigns
end ApnRigidity


namespace ApnRigidity

section DoubleLocal
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem doubleCoefficient_ratio (k t m a : K) (hm : m^2=k/t)
    (hm1 : m≠1) (ha : a≠0) (had : a+t+1≠0) :
    doubleCoefficient k t a/sixthB k t=
      ((a+(t+1)/(1+m))/(a*(a+t+1)))^2 := by
  have hB : sixthB k t=(1+m)^2 := by
    unfold sixthB
    rw [← hm,square_add_charTwo,one_pow]
  have hF : doubleCoefficient k t a=(1/a+m/(a+t+1))^2 := by
    unfold doubleCoefficient
    rw [← hm,square_add_charTwo (1/a) (m/(a+t+1)),div_pow,div_pow,one_pow]
  rw [hB,hF,← div_pow]
  have he := doubleRational_coefficient (t+1) m a hm1 ha
    (by simpa only [← add_assoc] using had)
  simpa only [← add_assoc] using congrArg (fun z : K => z^2) he

theorem doubleD_props (d m : K) (hd : d≠0) (hm0 : m≠0) (hm1 : m≠1) :
    d/(1+m)≠0 ∧ d≠d/(1+m) := by
  have hm' : 1+m≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hm1
  refine ⟨div_ne_zero hd hm',?_⟩
  intro he
  have h := (eq_div_iff hm').mp he
  have hz : d*m=0 := by linear_combination h
  exact (mul_ne_zero hd hm0) hz

/-- Ordinary local double-sign calculation after the affine Gauss
transform. This theorem performs the rational fibre reindexing,
not just a pointwise polynomial identity. -/
theorem doubleCompletedAt_rational (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (k t m r : K) (ht : t≠0) (ht1 : t≠1) (hm : m^2=k/t)
    (hm0 : m≠0) (hm1 : m≠1) (hr : r^2=(t+1)*t) :
    doubleCompletedAt χ ψ k t=
      gaussSumK χ ψ*(∑ z ∈ (nonzeroK : Finset K),
        ((quadraticRoots ((t+1)+z) (((t+1)/(1+m))*z)).card : ℂ)*
          (χ (1/z)*ψ (((t+1)/(1+m)+r)/z))) := by
  classical
  let d := t+1
  let D := d/(1+m)
  let e := D+r
  let f : K → ℂ := fun z => χ (1/z)*ψ (e/z)
  have hd : d≠0 := add_one_ne_zero_charTwo ht1
  obtain ⟨hD,hneq⟩ := doubleD_props d m hd hm0 hm1
  have hB : sixthB k t≠0 := by
    have hh : sixthB k t=(1+m)^2 := by
      unfold sixthB
      rw [← hm,square_add_charTwo,one_pow]
    rw [hh]
    exact pow_ne_zero 2 (by simpa only [add_comm] using add_one_ne_zero_charTwo hm1)
  have he : doubleCompletedAt χ ψ k t=
      gaussSumK χ ψ*(∑ a ∈ doubleRationalDomain d D, f (doubleRational d D a)) := by
    rw [doubleCompletedAt_integrate χ ψ hχ0 hmul hcube hn hzero hadd hψn,
      Finset.mul_sum,doubleRationalDomain,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    have had_eq : a+t+1=a+d := by dsimp [d]; ring
    rw [had_eq]
    by_cases ha : a=0
    · simp [ha]
    · by_cases had : a=d
      · subst a
        simp [add_self_charTwo]
      · have had0 : a+d≠0 := add_ne_zero_of_ne_charTwo had
        have ha' : a+t+1≠0 := by rw [had_eq]; exact had0
        have hratio := doubleCoefficient_ratio k t m a hm hm1 ha ha'
        change doubleCoefficient k t a/sixthB k t=((a+D)/(a*(a+t+1)))^2 at hratio
        rw [had_eq] at hratio
        by_cases haD : a=D
        · have hz : doubleCoefficient k t a/sixthB k t=0 := by
            rw [hratio,haD,add_self_charTwo,zero_div,zero_pow (by decide : 2≠0)]
          rw [if_neg (show ¬(a=0 ∨ a+d=0) from fun h => h.elim ha had0),if_neg hB,hz,hχ0]
          simp [haD]
        · let z := doubleRational d D a
          have haDom : a∈doubleRationalDomain d D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,had,haD⟩
          have hz : z≠0 := doubleRational_ne_zero d D a haDom
          have hroot : a^2+(d+z)*a=D*z := by
            have hh := doubleRational_fiber d D z hd hD hneq hz
            have haF : a∈(doubleRationalDomain d D).filter (fun a => doubleRational d D a=z) :=
              Finset.mem_filter.mpr ⟨haDom,rfl⟩
            rw [hh] at haF
            exact (mem_quadraticRoots _ _ _).mp haF
          have hratio' : doubleCoefficient k t a/sixthB k t=1/z^2 := by
            rw [hratio]
            dsimp [z,doubleRational]
            field_simp [ha,had0,add_ne_zero_of_ne_charTwo haD] <;> ring
          have hphase : ψ (doubleCoefficient k t a*sixthC a t/sixthB k t)=ψ (e/z) := by
            rw [show doubleCoefficient k t a*sixthC a t/sixthB k t=
              (doubleCoefficient k t a/sixthB k t)*sixthC a t by ring,hratio']
            have hC : sixthC a t=d*(a+t) := rfl
            rw [hC,show 1/z^2*(d*(a+t))=d*a/z^2+d*t/z^2 by ring,hadd,
              doubleRational_phase ψ hzero hadd hsquare d D a z hz hroot]
            have hr' : r^2=d*t := hr
            rw [← hr',← div_pow,hsquare,← hadd]
            congr 1
            unfold e
            ring
          rw [if_neg (show ¬(a=0 ∨ a+d=0) from fun h => h.elim ha had0),if_neg hB]
          rw [if_pos (show a≠0 ∧ a≠d ∧ a≠D from ⟨ha,had,haD⟩)]
          rw [hratio',double_character_recip_square χ hχ0 hmul hcube,hphase]
          change _=gaussSumK χ ψ*f z
          unfold f
          ring
  rw [he,doubleRational_weighted f d D hd hD hneq]

/-- The constant part of the ordinary rational fibre count is
another cubic Gauss integral. Its contribution is s*chi(e²). -/
theorem doubleRational_constant (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) (e : K) :
    gaussSumK χ ψ*(∑ z ∈ (nonzeroK : Finset K), χ (1/z)*ψ (e/z))=
      (Fintype.card K : ℂ)*χ (e^2) := by
  classical
  have he : (∑ z ∈ (nonzeroK : Finset K), χ (1/z)*ψ (e/z))=
      ∑ z ∈ (nonzeroK : Finset K), χ (1/z)*ψ (e*(1/z)) := by
    apply Finset.sum_congr rfl
    intro z _
    simp only [div_eq_mul_inv,one_mul]
  rw [he]
  unfold nonzeroK
  rw [reciprocal_nonzero_sum (fun z : K => χ z*ψ (e*z)),nonzero_sum_complete,
    gaussSum_scaled χ ψ hχ0 hmul hcube hn hzero]
  simp only [hχ0,zero_mul,sub_zero]
  have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
  rw [pow_two e,hmul]
  calc
    _=(gaussSumK χ ψ)^2*(χ e*χ e) := by ring
    _=_ := by rw [hg]

/-- At every ordinary t the rational quadratic multiplicity
splits into one plus its exact AS sign, with the z=d sign zero. -/
theorem doubleRational_split (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (d D e : K) :
    gaussSumK χ ψ*(∑ z ∈ (nonzeroK : Finset K),
      ((quadraticRoots (d+z) (D*z)).card : ℂ)*(χ (1/z)*ψ (e/z)))=
      (Fintype.card K : ℂ)*χ (e^2)+gaussSumK χ ψ*
        (∑ z ∈ (nonzeroK : Finset K), pairSign ψ (d+z) (D*z)*
          χ (1/z)*ψ (e/z)) := by
  classical
  simp_rw [quadratic_card_one_add_sign ψ hzero hadd hsquare hψn,add_mul,one_mul]
  rw [Finset.sum_add_distrib,mul_add,doubleRational_constant χ ψ hχ0 hmul hcube hn
    hzero hadd hsquare hψn]
  congr 2
  apply Finset.sum_congr rfl
  intro z _
  ring

end DoubleLocal
end ApnRigidity
