import ApnRigidity.FourthJoint
import ApnRigidity.KloostermanMoments

open scoped BigOperators Classical

namespace ApnRigidity

section KernelFourier
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Every nonzero quadratic-resolvent coordinate determines a unique
parameter. This unweighted fibre formula permits arbitrary weights
on the resolvent parameter, not only additive characters. -/
theorem quadratic_resolvent_parameter_sum (f : K → ℂ) (A : K) (hA : A≠0) :
    (∑ z ∈ (nonzeroK : Finset K), f (z+A/z))=
      ∑ b : K, ((quadraticRoots b A).card : ℂ)*f b := by
  classical
  have he := Finset.sum_fiberwise' (nonzeroK : Finset K)
    (fun z : K => z+A/z) f
  rw [← he]
  apply Finset.sum_congr rfl
  intro b _
  have hs : (nonzeroK : Finset K).filter (fun z => z+A/z=b)=quadraticRoots b A := by
    ext z
    simp only [Finset.mem_filter,nonzeroK,Finset.mem_univ,true_and,mem_quadraticRoots]
    constructor
    · rintro ⟨hz,h⟩
      have hh := congrArg (fun x : K => x*z) h
      change (z+A/z)*z=b*z at hh
      rw [add_mul,div_mul_cancel₀ _ hz] at hh
      have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
      linear_combination -hh+z^2*htwo
    · intro h
      have hz : z≠0 := by
        intro hz
        subst z
        simp at h
        exact hA h.symm
      refine ⟨hz,?_⟩
      apply mul_right_cancel₀ hz
      rw [add_mul,div_mul_cancel₀ _ hz]
      have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
      linear_combination -h+ z^2*htwo
  rw [hs,Finset.sum_const,nsmul_eq_mul]

theorem quadratic_zero_linear_card (A : K) :
    (quadraticRoots (0 : K) A).card=1 := by
  obtain ⟨r,hr⟩ := square_surjective_charTwo A
  change r^2=A at hr
  have he : quadraticRoots (0 : K) A=({r} : Finset K) := by
    ext x
    simp only [mem_quadraticRoots,zero_mul,add_zero,Finset.mem_singleton]
    constructor
    · intro h
      exact eq_of_square_eq_charTwo (h.trans hr.symm)
    · rintro rfl
      exact hr
  rw [he,Finset.card_singleton]

/-- Equation (2) of section 82, in its additive Fourier form.
The quadratic-resolvent fibres have exactly the required AS weights. -/
theorem kernelJ_as_phase (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (k : K) :
    kernelJ χ k=∑ h ∈ (puncturedK : Finset K),
      χ ((h+1)/h)*ψ (k*(h^2+h)) := by
  classical
  let S : Finset K := nonzeroK
  let P : Finset K := puncturedK
  have hχ1 := cubic_character_one χ hcube
  obtain ⟨c,hc,hnc⟩ := hn
  have hsum : (∑ b : K, χ (1+b))=0 := by
    have he := Equiv.sum_comp (translationEquivOC (1 : K)) χ
    change (∑ b : K, χ (b+1))=∑ b : K, χ b at he
    rw [multiplicative_sum_zero χ hmul c hc hnc] at he
    simpa only [add_comm] using he
  have hcomplete (k : K) :
      (∑ h ∈ S, χ ((h+1)/h)*ψ (k*(h^2+h)))=
        ∑ h ∈ P, χ ((h+1)/h)*ψ (k*(h^2+h)) := by
    symm
    apply Finset.sum_subset
    · intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hh).2.1⟩
    · intro h hh hnot
      have h1 : h=1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hh).2,hne⟩)
      simp [h1,add_self_charTwo,hχ0]
  have hboundary :
      (∑ h ∈ P, χ ((h+1)/h))= -1 := by
    have he := reciprocal_nonzero_sum (fun h : K => χ (1+h))
    have ht :
        (∑ h ∈ S, χ ((h+1)/h))=∑ h ∈ S, χ (1+1/h) := by
      apply Finset.sum_congr rfl
      intro h hh
      have h0 := (Finset.mem_filter.mp hh).2
      rw [show (h+1)/h=1+1/h by field_simp [h0]]
    have hf : (∑ h ∈ S, χ ((h+1)/h))= -1 := by
      rw [ht]
      change (∑ h ∈ Finset.univ.filter (fun h : K => h≠0), χ (1+1/h))=_
      rw [he,nonzero_sum_complete,hsum,add_zero,hχ1,zero_sub]
    have hh := hcomplete (0 : K)
    simp only [zero_mul,hzero,mul_one] at hh
    rw [← hh]
    exact hf
  by_cases hk : k=0
  · subst k
    simp only [zero_mul,hzero,mul_one]
    rw [kernelJ_zero χ hχ0 hmul hcube ⟨c,hc,hnc⟩]
    exact hboundary.symm
  by_cases hk1 : k=1
  · subst k
    rw [kernelJ_one χ hχ0 hmul hcube ⟨c,hc,hnc⟩]
    have he : ∀ h : K, ψ ((1 : K)*(h^2+h))=1 := by
      intro h
      rw [one_mul,hadd,hsquare,← hadd,add_self_charTwo,hzero]
    simp_rw [he,mul_one]
    exact hboundary.symm
  let A := k*(k+1)
  have hA : A≠0 := mul_ne_zero hk (add_one_ne_zero_charTwo hk1)
  have htrans :
      kernelJ χ k=∑ z ∈ S, χ (1+(z+A/z)) := by
    rw [kernelJ_complete χ hχ0]
    have ht := Equiv.sum_comp (translationEquivOC k)
      (fun x : K => χ (x*(x+1)/(x+k)))
    change (∑ z : K, χ ((z+k)*(z+k+1)/(z+k+k)))=_ at ht
    rw [← ht]
    have hh :
        (∑ z : K, χ ((z+k)*(z+k+1)/(z+k+k)))=
          ∑ z ∈ S, χ ((z+k)*(z+k+1)/(z+k+k)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z _ hz
      have hz0 : z=0 := by simpa [S,nonzeroK] using hz
      subst z
      simp [add_self_charTwo,hχ0]
    rw [hh]
    apply Finset.sum_congr rfl
    intro z hz
    have hz0 := (Finset.mem_filter.mp hz).2
    rw [add_assoc z k k,add_self_charTwo,add_zero]
    congr 1
    dsimp [A]
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    field_simp [hz0]
    ring_nf
    simp [htwo]
  rw [htrans,quadratic_resolvent_parameter_sum (fun b => χ (1+b)) A hA]
  have hcount : ∀ b : K, ((quadraticRoots b A).card : ℂ)*χ (1+b)=
      χ (1+b)+(if b=0 then 0 else ψ (A/b^2)*χ (1+b)) := by
    intro b
    by_cases hb : b=0
    · subst b
      simp [quadratic_zero_linear_card]
    · rw [quadratic_card_character ψ hzero hadd hsquare hψn b A hb,if_neg hb]
      ring
  simp_rw [hcount,Finset.sum_add_distrib]
  rw [hsum,zero_add]
  have hs :
      (∑ b : K, if b=0 then 0 else ψ (A/b^2)*χ (1+b))=
      ∑ b ∈ S, ψ (A/b^2)*χ (1+b) := by
    unfold S nonzeroK
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b=0 <;> simp [hb]
  rw [hs,← hcomplete k]
  have hinv := reciprocal_nonzero_sum (fun b : K => ψ (A/b^2)*χ (1+b))
  change (∑ h ∈ S, ψ (A/(1/h)^2)*χ (1+1/h))=∑ b ∈ S, ψ (A/b^2)*χ (1+b) at hinv
  rw [← hinv]
  apply Finset.sum_congr rfl
  intro h hh
  have hh0 := (Finset.mem_filter.mp hh).2
  have hp : A/(1/h)^2=A*h^2 := by field_simp [hh0]
  have ha : ψ (A*h^2)=ψ (k*(h^2+h)) := by
    dsimp [A]
    rw [show k*(k+1)*h^2=(k*h)^2+k*h^2 by ring,hadd,hsquare,
      ← hadd]
    congr 1
    ring
  rw [hp,ha,show (h+1)/h=1+1/h by field_simp [hh0]]
  ring

/-- The nonzero Artin–Schreier fibres of the J Fourier transform
are the actual quadratic resolvent for the cubic x³+x. -/
theorem kernelJ_as_fiber (χ : K → ℂ) (b : K) (hb : b≠0) :
    (∑ h ∈ (puncturedK : Finset K).filter (fun h => h^2+h=b),
      χ ((h+1)/h))=
      ∑ v ∈ quadraticRoots (1/b) (1 : K), χ v := by
  classical
  apply Finset.sum_bij (fun h _ => (h+1)/h)
  · intro h hh
    obtain ⟨hP,hb'⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh0,hh1⟩ := (Finset.mem_filter.mp hP).2
    apply (mem_quadraticRoots _ _ _).mpr
    have he : h*(h+1)=b := by linear_combination hb'
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    field_simp [hh0,hb]
    linear_combination he+(b*h+b)*htwo
  · intro h hh t ht he
    have hh0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.1
    have ht0 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
    have he' := (div_eq_div_iff hh0 ht0).mp he
    linear_combination -he'
  · intro v hv
    have he := (mem_quadraticRoots _ _ _).mp hv
    have hv0 : v≠0 := by
      intro h
      subst v
      simp at he
    have hv1 : v≠1 := by
      intro h
      subst v
      have hh : 1/b=0 := by linear_combination he
      exact (div_ne_zero one_ne_zero hb) hh
    have hd : v+1≠0 := add_one_ne_zero_charTwo hv1
    let h := 1/(v+1)
    have hh0 : h≠0 := div_ne_zero one_ne_zero hd
    have hh1 : h≠1 := by
      intro hh
      have h' := (div_eq_iff hd).mp hh
      apply hv0
      linear_combination -h'
    refine ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hh0,hh1⟩,?_⟩,?_⟩
    · dsimp [h]
      have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
      field_simp [hd]
      have hh := congrArg (fun z : K => b*z) he
      field_simp [hb] at hh
      linear_combination -hh+(1+v-b*v-b)*htwo
    · dsimp [h]
      field_simp [hd]
      have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
      linear_combination htwo
  · intros
    rfl

/-- The coefficient of each nonzero additive frequency is exactly
the cubic root count minus one, by the already certified filter.
This proves the elementary kernel formula of §83(5). -/
theorem kernelJ_phi_phase (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (k : K) :
    kernelJ χ k=1-(if k=0 then (Fintype.card K : ℂ) else 0)+
      ∑ r ∈ (puncturedK : Finset K), ψ (k*phiKernel r) := by
  classical
  let P : Finset K := puncturedK
  let S : Finset K := nonzeroK
  rw [kernelJ_as_phase χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn]
  have hf :
      (∑ h ∈ P, χ ((h+1)/h)*ψ (k*(h^2+h)))=
      ∑ b : K, ψ (k*b)*∑ h ∈ P.filter (fun h => h^2+h=b), χ ((h+1)/h) := by
    have he := Finset.sum_fiberwise_of_maps_to
      (fun h (_ : h∈P) => Finset.mem_univ (h^2+h))
      (fun h : K => χ ((h+1)/h)*ψ (k*(h^2+h)))
    rw [← he]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [(Finset.mem_filter.mp hh).2,mul_comm]
  rw [hf]
  have hcoeff : ∀ b : K, ψ (k*b)*∑ h ∈ P.filter (fun h => h^2+h=b), χ ((h+1)/h)=
      if b=0 then 0 else ψ (k*b)*(((cubicRoots 1 (1/b)).card : ℂ)-1) := by
    intro b
    by_cases hb : b=0
    · subst b
      rw [if_pos rfl]
      have he : P.filter (fun h => h^2+h=0)=∅ := by
        ext h
        simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
        intro hh
        obtain ⟨h0,h1⟩ := (Finset.mem_filter.mp hh.1).2
        have hprod : h*(h+1)=0 := by linear_combination hh.2
        exact (mul_eq_zero.mp hprod).elim h0 (add_one_ne_zero_charTwo h1)
      rw [he,Finset.sum_empty,mul_zero]
    · rw [if_neg hb,kernelJ_as_fiber χ b hb]
      have h := cubic_character_filter χ hχ0 hmul hcube hn ω (1 : K) (1/b) hω one_ne_zero
      simpa only [one_pow] using congrArg (fun z : ℂ => ψ (k*b)*z) h
  simp_rw [hcoeff]
  have hs :
      (∑ b : K, if b=0 then 0 else ψ (k*b)*(((cubicRoots 1 (1/b)).card : ℂ)-1))=
      ∑ b ∈ S, ψ (k*b)*(((cubicRoots 1 (1/b)).card : ℂ)-1) := by
    unfold S nonzeroK
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b=0 <;> simp [hb]
  rw [hs]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  have hphase : (∑ b ∈ S, ψ (k*b))=(if k=0 then (Fintype.card K : ℂ) else 0)-1 := by
    unfold S nonzeroK
    rw [nonzero_sum_complete,mul_zero,hzero]
    have he : (∑ b : K, ψ (k*b))=∑ b : K, ψ (b*k) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_comm]
    rw [he,additive_sum_diagonal ψ hzero hadd hψn]
  rw [hphase]
  have hcountsum :
      (∑ b ∈ S, ψ (k*b)*((cubicRoots 1 (1/b)).card : ℂ))=
        ∑ x ∈ P, ψ (k*(1/(x^3+x))) := by
    have hx (x : K) : x^3+x=0 ↔ x=0 ∨ x=1 := by
      have he : x^3+x=x*(x+1)^2 := by
        rw [square_add_charTwo,one_pow]
        ring
      rw [he,mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0)]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · by_cases hx1 : x=1
          · exact Or.inr hx1
          · exact False.elim (add_one_ne_zero_charTwo hx1 h)
      · rintro (rfl | rfl) <;> simp [add_self_charTwo]
    have hmap : ∀ x∈P, 1/(x^3+x)∈S := by
      intro x hx'
      obtain ⟨hx0,hx1⟩ := (Finset.mem_filter.mp hx').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        div_ne_zero one_ne_zero (fun h => ((hx x).mp h).elim hx0 hx1)⟩
    have he := Finset.sum_fiberwise_of_maps_to hmap (fun x : K => ψ (k*(1/(x^3+x))))
    rw [← he]
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 := (Finset.mem_filter.mp hb).2
    have hset : P.filter (fun x => 1/(x^3+x)=b)=cubicRoots 1 (1/b) := by
      ext x
      simp only [Finset.mem_filter,mem_cubicRoots,one_mul]
      constructor
      · intro h
        have he := congrArg (fun z : K => 1/z) h.2
        simpa only [reciprocal_involution (1 : K) _ one_ne_zero] using he
      · intro h
        have hne : x^3+x≠0 := by rw [h]; exact div_ne_zero one_ne_zero hb0
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
        · intro hz
          apply hne
          simp [hz]
        · intro hz
          apply hne
          simp [hz,add_self_charTwo]
        · rw [h,reciprocal_involution (1 : K) b one_ne_zero]
    rw [hset]
    have hconst : (∑ x ∈ cubicRoots 1 (1/b), ψ (k*(1/(x^3+x))))=
        ∑ _x ∈ cubicRoots 1 (1/b), ψ (k*b) := by
      apply Finset.sum_congr rfl
      intro x hx
      have h := (mem_cubicRoots 1 (1/b) x).mp hx
      rw [one_mul] at h
      rw [h,reciprocal_involution (1 : K) b one_ne_zero]
    rw [hconst,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hcountsum]
  have hrecip : (∑ x ∈ P, ψ (k*(1/(x^3+x))))=
      ∑ r ∈ P, ψ (k*phiKernel r) := by
    apply Finset.sum_bij (fun x _ => 1/x)
    · intro x hx
      obtain ⟨hx0,hx1⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero one_ne_zero hx0,?_⟩
      intro h
      have hh := (div_eq_iff hx0).mp h
      apply hx1
      simpa using hh.symm
    · intro x _ y _ h
      have hh := congrArg (fun z : K => 1/z) h
      simpa only [reciprocal_involution (1 : K) _ one_ne_zero] using hh
    · intro r hr
      obtain ⟨hr0,hr1⟩ := (Finset.mem_filter.mp hr).2
      refine ⟨1/r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        div_ne_zero one_ne_zero hr0,?_⟩,reciprocal_involution (1 : K) r one_ne_zero⟩
      intro h
      have hh := (div_eq_iff hr0).mp h
      apply hr1
      simpa using hh.symm
    · intro x hx
      obtain ⟨hx0,hx1⟩ := (Finset.mem_filter.mp hx).2
      have hxp : x+1≠0 := add_one_ne_zero_charTwo hx1
      have hp : 1/(x^3+x)=phiKernel (1/x) := by
        unfold phiKernel
        have he : x^3+x=x*(x+1)^2 := by rw [square_add_charTwo,one_pow]; ring
        rw [he]
        have h : 1+1/x=(x+1)/x := by field_simp [hx0]
        rw [h]
        field_simp [hx0,hxp] <;> ring
      rw [hp]
  rw [hrecip]
  ring


theorem ordinaryKl_square (ψ : K → ℂ) (hsquare : ∀ x, ψ (x^2)=ψ x) (a : K) :
    ordinaryKl ψ (a^2)=ordinaryKl ψ a := by
  classical
  unfold ordinaryKl
  have he := square_nonzero_sum (fun x : K => ψ (x+a^2/x))
  rw [← he]
  apply Finset.sum_congr rfl
  intro x hx
  have hx0 := (Finset.mem_filter.mp hx).2
  rw [show x^2+a^2/x^2=(x+a/x)^2 by
    rw [square_add_charTwo,div_pow],hsquare]

theorem punctured_translate_one (f : K → ℂ) :
    (∑ x ∈ (puncturedK : Finset K), f (x+1))=
      ∑ x ∈ (puncturedK : Finset K), f x := by
  classical
  apply Finset.sum_bij (fun x _ => x+1)
  · intro x hx
    obtain ⟨hx0,hx1⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,add_one_ne_zero_charTwo hx1,?_⟩
    intro he
    exact hx0 (add_right_cancel (he.trans (zero_add (1 : K)).symm))
  · intro x _ y _ h
    exact add_right_cancel h
  · intro y hy
    obtain ⟨hy0,hy1⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨y+1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,add_one_ne_zero_charTwo hy1,?_⟩,?_⟩
    · intro he
      exact hy0 (add_right_cancel (he.trans (zero_add (1 : K)).symm))
    · rw [add_assoc,add_self_charTwo,add_zero]
  · intros
    rfl

/-- Elementary Kloosterman expression of the actual J kernel.
Only the already certified cubic filter and additive character
laws are used; no separate binary Kloosterman identity is assumed. -/
theorem kernelJ_ordinaryKl (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (k : K) (hk : k≠0) :
    kernelJ χ k=ψ k*ordinaryKl ψ (k^3*(k+1)) := by
  classical
  obtain ⟨t,ht⟩ := square_surjective_charTwo k
  change t^2=k at ht
  have hψt : ψ t=ψ k := by rw [← ht,hsquare]
  have hψk : ψ k*ψ k=1 := by rw [← hadd,add_self_charTwo,hzero]
  rw [kernelJ_phi_phase χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω,
    if_neg hk,sub_zero]
  have hshift := punctured_translate_one (fun r : K => ψ (k*phiKernel r))
  rw [← hshift]
  have hterm : ∀ a ∈ (puncturedK : Finset K),
      ψ (k*phiKernel (a+1))=ψ k*ψ (k*a+(k+t)/a) := by
    intro a ha
    have ha0 := (Finset.mem_filter.mp ha).2.1
    have ha1 : a+1≠1 := by
      intro h
      exact ha0 (add_right_cancel (h.trans (zero_add (1 : K)).symm))
    have hphi : phiKernel (a+1)=1+a+1/a+1/a^2 := by
      rw [phiKernel_add_p (a+1) ha1]
      unfold pKernel
      have hh : 1+(a+1)=a := by
        rw [add_comm 1 (a+1),add_assoc,add_self_charTwo,add_zero]
      rw [hh]
      field_simp [ha0]
      ring
    rw [hphi,show k*(1+a+1/a+1/a^2)=k+(k*a+k/a+k/a^2) by ring,hadd]
    congr 1
    have hp : ψ (k/a^2)=ψ (t/a) := by
      rw [← ht,← div_pow,hsquare]
    rw [hadd (k*a+k/a),hp,← hadd]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm,← Finset.mul_sum]
  let f : K → ℂ := fun a => ψ (k*a+(k+t)/a)
  have he : (∑ a ∈ (puncturedK : Finset K), f a)=
      (∑ a ∈ (nonzeroK : Finset K), f a)-f 1 := by
    unfold puncturedK nonzeroK
    rw [sum_remove_zero_one,nonzero_sum_complete]
  have hscale : (∑ a ∈ (nonzeroK : Finset K), f a)=ordinaryKl ψ (k*(k+t)) := by
    unfold ordinaryKl nonzeroK
    have hh := multiplicative_scale_nonzero_sum
      (fun a : K => ψ (a+k*(k+t)/a)) k hk
    rw [← hh]
    apply Finset.sum_congr rfl
    intro a ha
    have ha0 := (Finset.mem_filter.mp ha).2
    dsimp [f]
    rw [show k*(k+t)/(k*a)=(k+t)/a by field_simp [hk,ha0]]
  have h1 : f 1=ψ t := by
    dsimp [f]
    rw [mul_one,div_one,← add_assoc,add_self_charTwo,zero_add]
  have harg : (k*(k+t))^2=k^3*(k+1) := by
    rw [mul_pow,square_add_charTwo,ht]
    ring
  change 1+ψ k*(∑ a ∈ (puncturedK : Finset K), f a)=_
  rw [he,hscale,h1,hψt,← harg,ordinaryKl_square ψ hsquare]
  linear_combination -hψk

theorem kernelJ_total_zero (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    (∑ k : K, kernelJ χ k)=0 := by
  classical
  simp_rw [kernelJ_as_phase χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h hh
  obtain ⟨hh0,hh1⟩ := (Finset.mem_filter.mp hh).2
  have hne : h^2+h≠0 := by
    have he : h^2+h=h*(h+1) := by ring
    rw [he]
    exact mul_ne_zero hh0 (add_one_ne_zero_charTwo hh1)
  rw [← Finset.mul_sum,additive_sum_diagonal ψ hzero hadd hψn,if_neg hne,mul_zero]

end KernelFourier
end ApnRigidity
