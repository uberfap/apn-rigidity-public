import ApnRigidity.SplitMultiplier
import ApnRigidity.KernelFourier

open scoped BigOperators Classical

namespace ApnRigidity

section SplitDensity
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def splitTraceDensity (r : K) : ℂ :=
  ∑ x ∈ (nonzeroK : Finset K), ∑ y ∈ (nonzeroK : Finset K),
    if splitTraceProduct x y=r then 1 else 0

/-- At fixed sum t and product p, the trace-product equation is
linear in p. This uses the original split representatives (x,y,1);
no cubic extension or projective trace-one normalization is needed. -/
theorem splitTraceProduct_equation (x y r : K) (hx : x≠0) (hy : y≠0) :
    splitTraceProduct x y=r ↔
      (r+(x+y)+1)*(x*y)=(x+y)*(x+y+1) := by
  have he : splitTraceProduct x y*(x*y)=(x+y+1)*(x+y+x*y) := by
    unfold splitTraceProduct
    field_simp [hx,hy] <;> ring
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  constructor
  · intro h
    rw [h] at he
    linear_combination he+((x+y+1)*(x*y))*htwo
  · intro h
    apply mul_right_cancel₀ (mul_ne_zero hx hy)
    rw [he]
    linear_combination -h+((x+y+1)*(x*y))*htwo

theorem splitTraceDensity_one :
    splitTraceDensity (1 : K)=3*(Fintype.card K : ℂ)-5 := by
  classical
  let S : Finset K := nonzeroK
  have hcard : (S.card : ℂ)=(Fintype.card K : ℂ)-1 := by
    have he := nonzero_sum_complete (fun _ : K => (1 : ℂ))
    simpa [S,nonzeroK] using he
  unfold splitTraceDensity
  change (∑ x ∈ S, ∑ y ∈ S, if splitTraceProduct x y=1 then (1 : ℂ) else 0)=_
  have hi : ∀ x∈S, (∑ y ∈ S, if splitTraceProduct x y=1 then (1 : ℂ) else 0)=
      if x=1 then (S.card : ℂ) else 2 := by
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    have he :
        (∑ y ∈ S, if splitTraceProduct x y=1 then (1 : ℂ) else 0)=
        ∑ y ∈ S, if x=1 ∨ y=1 ∨ x=y then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : x=1 ∨ y=1 ∨ x=y
      · rw [if_pos ((splitTraceProduct_one x y hx0 (Finset.mem_filter.mp hy).2).mpr h),if_pos h]
      · rw [if_neg (fun he => h ((splitTraceProduct_one x y hx0 (Finset.mem_filter.mp hy).2).mp he)),if_neg h]
    rw [he]
    by_cases h : x=1
    · simp [h]
    · rw [if_neg h,← Finset.sum_filter]
      have hset : S.filter (fun y => x=1 ∨ y=1 ∨ x=y)=({1,x} : Finset K) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,
          S,nonzeroK,Finset.mem_univ,true_and,h,false_or]
        constructor
        · intro hh
          exact hh.2.elim Or.inl (fun he => Or.inr he.symm)
        · rintro (rfl | rfl)
          · simp
          · simp [hx0]
      rw [hset]
      simp [Ne.symm h]
  rw [Finset.sum_congr rfl hi]
  have hterm : ∀ x : K, (if x=1 then (S.card : ℂ) else 2)=
      2+(if x=1 then (S.card : ℂ)-2 else 0) := by
    intro x
    by_cases hx : x=1 <;> simp [hx] <;> ring
  simp_rw [hterm,Finset.sum_add_distrib]
  have h1 : (1 : K)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero⟩
  simp [h1,hcard]
  ring

def splitPairProduct (r t : K) : K :=
  t*(t+1)/(r+t+1)

noncomputable def splitSumDomain (r : K) : Finset K :=
  Finset.univ.filter (fun t => t≠0 ∧ t≠1 ∧ r+t+1≠0)

theorem splitSum_domain_equiv (r x t : K) (hr : r≠0) (hr1 : r≠1) :
    (x≠0 ∧ t+x≠0 ∧ splitTraceProduct x (t+x)=r) ↔
      (t∈splitSumDomain r ∧ x∈quadraticRoots t (splitPairProduct r t)) := by
  classical
  have hsum : x+(t+x)=t := by
    rw [add_comm t x,← add_assoc,add_self_charTwo,zero_add]
  constructor
  · rintro ⟨hx,hy,he⟩
    have h := (splitTraceProduct_equation x (t+x) r hx hy).mp he
    rw [hsum] at h
    have ht0 : t≠0 := by
      intro ht
      subst t
      simp only [zero_add,add_zero,zero_mul,mul_zero] at h
      exact (mul_ne_zero (add_one_ne_zero_charTwo hr1) (mul_ne_zero hx hx)) h
    have ht1 : t≠1 := by
      intro ht
      subst t
      simp only [add_assoc,add_self_charTwo,add_zero,mul_zero] at h
      exact (mul_ne_zero hr (mul_ne_zero hx hy)) h
    have hd : r+t+1≠0 := by
      intro hd
      rw [hd,zero_mul] at h
      exact (mul_ne_zero ht0 (add_one_ne_zero_charTwo ht1)) h.symm
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht0,ht1,hd⟩,
      (mem_quadraticRoots _ _ _).mpr ?_⟩
    unfold splitPairProduct
    apply (eq_div_iff hd).mpr
    linear_combination h
  · rintro ⟨ht,hx⟩
    obtain ⟨ht0,ht1,hd⟩ := (Finset.mem_filter.mp ht).2
    have hc : splitPairProduct r t≠0 := div_ne_zero
      (mul_ne_zero ht0 (add_one_ne_zero_charTwo ht1)) hd
    have hx' := (mem_quadraticRoots _ _ _).mp hx
    have hxprod : x*(t+x)=splitPairProduct r t := by linear_combination hx'
    have hne := fun h : x*(t+x)=0 => hc (hxprod.symm.trans h)
    have hx0 : x≠0 := fun h => hne (by rw [h,zero_mul])
    have hy0 : t+x≠0 := fun h => hne (by rw [h,mul_zero])
    refine ⟨hx0,hy0,(splitTraceProduct_equation x (t+x) r hx0 hy0).mpr ?_⟩
    rw [hsum,hxprod]
    unfold splitPairProduct
    field_simp [hd]

/-- Every ordinary split trace-product fibre is exactly one
Artin–Schreier pair count for each permitted sum parameter. -/
theorem splitTraceDensity_as_sum (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (r : K) (hr : r≠0) (hr1 : r≠1) :
    splitTraceDensity r=
      ∑ t ∈ splitSumDomain r, (1+ψ ((t+1)/(t*(r+t+1)))) := by
  classical
  unfold splitTraceDensity nonzeroK
  have he :
      (∑ x ∈ Finset.univ.filter (fun x : K => x≠0),
        ∑ y ∈ Finset.univ.filter (fun y : K => y≠0),
        if splitTraceProduct x y=r then (1 : ℂ) else 0)=
      ∑ x : K, ∑ y : K, if x≠0 ∧ y≠0 ∧ splitTraceProduct x y=r then 1 else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x=0
    · simp [hx]
    · rw [if_pos hx,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y=0 <;> simp [hx,hy]
  rw [he]
  have hshift :
      (∑ x : K, ∑ y : K, if x≠0 ∧ y≠0 ∧ splitTraceProduct x y=r then (1 : ℂ) else 0)=
      ∑ t : K, ∑ x : K,
        if x≠0 ∧ t+x≠0 ∧ splitTraceProduct x (t+x)=r then 1 else 0 := by
    calc
      _=∑ x : K, ∑ t : K, if x≠0 ∧ t+x≠0 ∧ splitTraceProduct x (t+x)=r then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact (Equiv.sum_comp (translationEquivOC x)
          (fun y : K => if x≠0 ∧ y≠0 ∧ splitTraceProduct x y=r then (1 : ℂ) else 0)).symm
      _=_ := Finset.sum_comm
  rw [hshift]
  simp_rw [splitSum_domain_equiv r _ _ hr hr1]
  have hfilter : (∑ t ∈ splitSumDomain r, (1+ψ ((t+1)/(t*(r+t+1)))))=
      ∑ t : K, if t∈splitSumDomain r then (1+ψ ((t+1)/(t*(r+t+1)))) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t∈splitSumDomain r
  · simp only [ht,true_and,if_true]
    have hs : (∑ x : K, if x∈quadraticRoots t (splitPairProduct r t) then (1 : ℂ) else 0)=
        ((quadraticRoots t (splitPairProduct r t)).card : ℂ) := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun x : K => x∈quadraticRoots t (splitPairProduct r t))=
          quadraticRoots t (splitPairProduct r t) := by ext x; simp
      rw [he]
      simp
    rw [hs,quadratic_card_character ψ hzero hadd hsquare hn t _
      (Finset.mem_filter.mp ht).2.1]
    unfold splitPairProduct
    have ht0 := (Finset.mem_filter.mp ht).2.1
    have hd := (Finset.mem_filter.mp ht).2.2.2
    rw [show (t*(t+1)/(r+t+1))/t^2=(t+1)/(t*(r+t+1)) by
      field_simp [ht0,hd] <;> ring]
  · simp [ht]


theorem scale_punctured_sum (f : K → ℂ) (d : K) (hd : d≠0) :
    (∑ a ∈ (puncturedK : Finset K), f (d*a))=
      ∑ t ∈ Finset.univ.filter (fun t : K => t≠0 ∧ t≠d), f t := by
  classical
  apply Finset.sum_bij (fun a _ => d*a)
  · intro a ha
    obtain ⟨ha0,ha1⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mul_ne_zero hd ha0,
      fun h => ha1 (mul_left_cancel₀ hd (h.trans (mul_one d).symm))⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hd h
  · intro t ht
    obtain ⟨ht0,htd⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨t/d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero ht0 hd,?_⟩,?_⟩
    · intro h
      exact htd (by simpa using (div_eq_iff hd).mp h)
    · rw [mul_comm,div_mul_cancel₀ _ hd]
  · intros
    rfl

/-- The direct split trace-product distribution. It differs from
the cubic-field density of §82 by a constant six away from r=1.
This eliminates the cubic extension from the multiplier proof. -/
theorem splitTraceDensity_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (r : K) (hr : r≠0) (hr1 : r≠1) :
    splitTraceDensity r=(Fintype.card K : ℂ)-5+kernelJ χ (1/(1+r)) := by
  classical
  let d := r+1
  have hd : d≠0 := add_one_ne_zero_charTwo hr1
  have hd1 : d≠1 := by
    intro h
    exact hr (add_right_cancel (h.trans (zero_add (1 : K)).symm))
  let T : Finset K := Finset.univ.filter (fun t : K => t≠0 ∧ t≠d)
  let f : K → ℂ := fun t => 1+ψ ((t+1)/(t*(r+t+1)))
  have ht1 : (1 : K)∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero,Ne.symm hd1⟩
  have hdomain : splitSumDomain r=T.erase 1 := by
    ext t
    simp only [splitSumDomain,T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    have he : r+t+1=t+d := by dsimp [d]; ring
    rw [he]
    have hne : t+d≠0 ↔ t≠d := by
      constructor
      · intro h ht
        rw [ht,add_self_charTwo] at h
        exact h rfl
      · exact add_ne_zero_of_ne_charTwo
    rw [hne]
    tauto
  have h1 : f 1=2 := by simp [f,add_self_charTwo,hzero]; ring
  have hpart := Finset.sum_erase_add T f ht1
  rw [h1] at hpart
  rw [splitTraceDensity_as_sum ψ hzero hadd hsquare hψn r hr hr1,hdomain]
  change (∑ t ∈ T.erase 1, f t)=_
  have hsum : (∑ t ∈ T.erase 1, f t)=(∑ t ∈ T, f t)-2 := by linear_combination hpart
  rw [hsum,← scale_punctured_sum f d hd]
  have hmob := punctured_mobius_sum (fun w : K => f (d*w))
  rw [← hmob]
  let g : K → ℂ := fun w => 1+ψ (1/d+(1/w+r*w)/d^2)
  have hterm : ∀ w ∈ (puncturedK : Finset K), f (d*(w/(1+w)))=g w := by
    intro w hw
    obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
    have hw' : 1+w≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hw1
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    have hden : r+d*(w/(1+w))+1=d/(1+w) := by
      dsimp [d]
      field_simp [hw']
      linear_combination (r+1)*w*htwo
    have hnum : d*(w/(1+w))+1=(1+r*w)/(1+w) := by
      dsimp [d]
      field_simp [hw']
      linear_combination w*htwo
    unfold f g
    rw [hnum,hden]
    congr 2
    have hcalc :
        ((1+r*w)/(1+w))/(d*(w/(1+w))*(d/(1+w)))=
          1/d+(1/w+r*w)/d^2 := by
      field_simp [hw',hw0,hd]
      dsimp [d]
      ring
    exact hcalc
  rw [Finset.sum_congr rfl hterm]
  have hg1 : g 1=2 := by
    unfold g
    simp only [div_one,mul_one]
    have he : 1/d+(1+r)/d^2=0 := by
      rw [add_comm 1 r]
      change 1/d+d/d^2=0
      have hh : d/d^2=1/d := by field_simp [hd]
      rw [hh,add_self_charTwo]
    rw [he,hzero]
    ring
  have hcomplete :
      (∑ w ∈ (puncturedK : Finset K), g w)=
      (∑ w ∈ (nonzeroK : Finset K), g w)-2 := by
    unfold puncturedK nonzeroK
    rw [sum_remove_zero_one,nonzero_sum_complete,hg1]
  rw [hcomplete]
  have hcard : ((nonzeroK : Finset K).card : ℂ)=(Fintype.card K : ℂ)-1 := by
    have h := nonzero_sum_complete (fun _ : K => (1 : ℂ))
    simpa [nonzeroK] using h
  have hscale :
      (∑ w ∈ (nonzeroK : Finset K), ψ ((1/w+r*w)/d^2))=
      ordinaryKl ψ (r/d^4) := by
    unfold ordinaryKl nonzeroK
    have hrd : r/d^2≠0 := div_ne_zero hr (pow_ne_zero 2 hd)
    have hh := multiplicative_scale_nonzero_sum
      (fun a : K => ψ (a+(r/d^4)/a)) (r/d^2) hrd
    rw [← hh]
    apply Finset.sum_congr rfl
    intro w hw
    have hw0 := (Finset.mem_filter.mp hw).2
    congr 1
    field_simp [hr,hd,hw0] <;> ring
  unfold g
  simp_rw [hadd,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_const,nsmul_eq_mul,hcard,hscale]
  have harg : (1/d)^3*(1/d+1)=r/d^4 := by
    have he : 1/d+1=r/d := by
      field_simp [hd]
      dsimp [d]
      rw [add_comm r 1,← add_assoc,add_self_charTwo,zero_add]
    rw [he]
    field_simp [hd] <;> ring
  have hJ := kernelJ_ordinaryKl χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω
    (1/d) (div_ne_zero one_ne_zero hd)
  rw [harg] at hJ
  have hd' : d=1+r := by dsimp [d]; rw [add_comm]
  rw [← hd',hJ]
  ring

end SplitDensity
end ApnRigidity
