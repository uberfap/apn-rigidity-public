import ApnRigidity.QuinticGaussSign

open scoped BigOperators Classical

namespace ApnRigidity

section QuinticDistribution
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- On the trace kernel the computed quadratic phase is precisely
the elementary symmetric phase of §80(1). -/
theorem quinticGauss_symmetric (ψ : L → ℂ) (j : ℕ) (A B : L)
    (hA : A^(4^j)=A)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) :
    quinticGauss ψ j A B=
      ∑ v ∈ (traceZeroDomain j : Finset L),
        ψ (A*quinticE3 (4^j) v+B*quinticE2 (4^j) v) := by
  classical
  unfold quinticGauss quinticQuadratic
  apply Finset.sum_congr rfl
  intro v hv
  have he := quinticE3_trace_zero (4^j) v ((mem_traceZeroDomain j v).mp hv)
  have htrace : ψ (A*v^3)=ψ (A*quinticE3 (4^j) v) := by
    rw [← additive_quintic_trace ψ j hzero hadd hsquare (A*v^3),
      quinticT_scale _ A _ hA,← he]
  rw [hadd (A*v^3) _,hadd (A*quinticE3 (4^j) v) _,htrace]

theorem quinticFixed_translate_sum (j : ℕ) (f : L → ℂ) (a : L)
    (ha : a^(4^j)=a) :
    (∑ x ∈ (quinticFixedDomain j : Finset L), f (x+a))=
      ∑ x ∈ (quinticFixedDomain j : Finset L), f x := by
  classical
  apply Finset.sum_bij (fun x _ => x+a)
  · intro x hx
    apply (mem_quinticFixedDomain j _).mpr
    rw [fourPower_add,(mem_quinticFixedDomain j x).mp hx,ha]
  · intro x hx y hy he
    exact add_right_cancel he
  · intro y hy
    refine ⟨y+a,?_,?_⟩
    · apply (mem_quinticFixedDomain j _).mpr
      rw [fourPower_add,(mem_quinticFixedDomain j y).mp hy,ha]
    · rw [add_assoc,add_self_charTwo,add_zero]
  · intros
    rfl

/-- Additive orthogonality on the actual embedded fixed field.
Nontriviality of the restriction follows by taking a relative trace. -/
theorem quinticFixed_character_sum (ψ : L → ℂ) (j : ℕ) (c : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hc : c^(4^j)=c)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ x ∈ (quinticFixedDomain j : Finset L), ψ (x*c))=
      if c=0 then ((quinticFixedDomain j : Finset L).card : ℂ) else 0 := by
  classical
  by_cases hc0 : c=0
  · simp [hc0,hzero]
  · rw [if_neg hc0]
    obtain ⟨t,ht⟩ := hnontrivial
    have hn := (binary_character_values ψ hzero hadd t).resolve_left ht
    let a := quinticT (4^j) t/c
    have ha : a^(4^j)=a := by
      dsimp [a]
      rw [div_pow,quinticT_fixed j t hcard,hc]
    have hac : ψ (a*c)= -1 := by
      dsimp [a]
      rw [div_mul_cancel₀ _ hc0,additive_quintic_trace ψ j hzero hadd hsquare,hn]
    have he := quinticFixed_translate_sum j (fun x => ψ (x*c)) a ha
    change (∑ x ∈ (quinticFixedDomain j : Finset L), ψ ((x+a)*c))=_ at he
    have hterm : ∀ x : L, ψ ((x+a)*c)= -ψ (x*c) := by
      intro x
      rw [add_mul,hadd,hac,mul_neg_one]
    simp_rw [hterm,Finset.sum_neg_distrib] at he
    linear_combination -he/2

theorem quinticFixed_double_character_sum (ψ : L → ℂ) (j : ℕ) (c d : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hc : c^(4^j)=c) (hd : d^(4^j)=d)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ A ∈ (quinticFixedDomain j : Finset L),
      ∑ B ∈ (quinticFixedDomain j : Finset L), ψ (A*c+B*d))=
      if c=0 ∧ d=0 then ((quinticFixedDomain j : Finset L).card : ℂ)^2 else 0 := by
  classical
  simp_rw [hadd,← Finset.mul_sum,← Finset.sum_mul]
  rw [quinticFixed_character_sum ψ j c hcard hc hzero hadd hsquare hnontrivial,
    quinticFixed_character_sum ψ j d hcard hd hzero hadd hsquare hnontrivial]
  by_cases hc0 : c=0 <;> by_cases hd0 : d=0 <;> simp [hc0,hd0,pow_two]

noncomputable def quinticCoeffCount (j : ℕ) (p q : L) : ℕ :=
  ((traceZeroDomain j : Finset L).filter
    (fun v => quinticE2 (4^j) v=p ∧ quinticE3 (4^j) v=q)).card

/-- The actual two-frequency Fourier inversion, with no numerical
Gauss-sum evaluation used yet. -/
theorem quinticCoeffCount_fourier (ψ : L → ℂ) (j : ℕ) (p q : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hp : p^(4^j)=p) (hq : q^(4^j)=q)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ A ∈ (quinticFixedDomain j : Finset L),
      ∑ B ∈ (quinticFixedDomain j : Finset L),
        ψ (A*q+B*p)*quinticGauss ψ j A B)=
      ((quinticFixedDomain j : Finset L).card : ℂ)^2*(quinticCoeffCount j p q : ℂ) := by
  classical
  let F : Finset L := quinticFixedDomain j
  let V : Finset L := traceZeroDomain j
  let H : L → L → L → ℂ := fun A B v =>
    ψ (A*(quinticE3 (4^j) v+q)+B*(quinticE2 (4^j) v+p))
  have he :
      (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p)*quinticGauss ψ j A B)=
      ∑ A ∈ F, ∑ B ∈ F, ∑ v ∈ V, H A B v := by
    apply Finset.sum_congr rfl
    intro A hA
    apply Finset.sum_congr rfl
    intro B _
    rw [quinticGauss_symmetric ψ j A B ((mem_quinticFixedDomain j A).mp hA)
      hzero hadd hsquare,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [← hadd]
    unfold H
    congr 1
    ring
  change (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p)*quinticGauss ψ j A B)=_
  rw [he]
  have hswap :
      (∑ A ∈ F, ∑ B ∈ F, ∑ v ∈ V, H A B v)=
      ∑ v ∈ V, ∑ A ∈ F, ∑ B ∈ F, H A B v := by
    calc
      _ = ∑ A ∈ F, ∑ v ∈ V, ∑ B ∈ F, H A B v := by
        apply Finset.sum_congr rfl
        intro A _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  have hmain :
      (∑ v ∈ V, ∑ A ∈ F, ∑ B ∈ F, H A B v)=
      ∑ v ∈ V, if quinticE2 (4^j) v=p ∧ quinticE3 (4^j) v=q
        then (F.card : ℂ)^2 else 0 := by
    apply Finset.sum_congr rfl
    intro v hv
    have he3 : (quinticE3 (4^j) v)^(4^j)=quinticE3 (4^j) v := by
      rw [quinticE3_trace_zero _ v ((mem_traceZeroDomain j v).mp hv),
        quinticT_fixed j _ hcard]
    have hc : (quinticE3 (4^j) v+q)^(4^j)=quinticE3 (4^j) v+q := by
      rw [fourPower_add,he3,hq]
    have hd : (quinticE2 (4^j) v+p)^(4^j)=quinticE2 (4^j) v+p := by
      rw [fourPower_add,quinticE2_fixed j v hcard,hp]
    unfold H
    rw [quinticFixed_double_character_sum ψ j _ _ hcard hc hd
      hzero hadd hsquare hnontrivial]
    have hz : ∀ a b : L, a+b=0 ↔ a=b := by
      intro a b
      constructor
      · intro h
        have he : a+b+b=0+b := congrArg (fun z : L => z+b) h
        rw [add_assoc,add_self_charTwo,add_zero,zero_add] at he
        exact he
      · rintro rfl
        exact add_self_charTwo a
    simp only [hz,and_comm]
    rfl
  rw [hmain,← Finset.sum_filter]
  change ((∑ _v ∈ V.filter (fun v => quinticE2 (4^j) v=p ∧
    quinticE3 (4^j) v=q), (F.card : ℂ)^2))=_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold quinticCoeffCount
  change _=(F.card : ℂ)^2*((V.filter (fun v => quinticE2 (4^j) v=p ∧
    quinticE3 (4^j) v=q)).card : ℂ)
  ring

/-- Joint coefficient distribution of §80(2), expressed as an exact
complex-cast integer count. The two-frequency Fourier sum is fully
evaluated using the actual flat Gauss theorem. -/
theorem quinticCoeffCount_value {K : Type*} [Field K] [Fintype K]
    (i : K →+* L) (ψ : L → ℂ) (j : ℕ) (p q : L)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hp : p^(4^j)=p) (hq : q^(4^j)=q)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (quinticCoeffCount j p q : ℂ)=
      ((4 : ℂ)^j)^2-1+(if p=0 ∧ q=0 then ((4 : ℂ)^j)^2 else 0) := by
  classical
  let s : ℂ := (4 : ℂ)^j
  let F : Finset L := quinticFixedDomain j
  have hf : F.card=4^j := quinticFixedDomain_card i j hj hK
  have hfc : (F.card : ℂ)=s := by rw [hf,Nat.cast_pow]; norm_num [s]
  have h0 : (0 : L) ∈ F := by
    apply (mem_quinticFixedDomain j 0).mpr
    exact zero_pow (pow_ne_zero _ (by decide : (4 : ℕ) ≠ 0))
  have hfourier := quinticCoeffCount_fourier ψ j p q hcard hp hq hzero hadd
    hsquare hnontrivial
  have he :
      (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p)*quinticGauss ψ j A B)=
      s^2*(∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p))+(s^4-s^2) := by
    have hterm :
        (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p)*quinticGauss ψ j A B)=
        ∑ A ∈ F, ∑ B ∈ F, (s^2*ψ (A*q+B*p)+
          (if A=0 ∧ B=0 then s^4-s^2 else 0)) := by
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      rw [quinticGauss_value i ψ j A B hj hK hcard
        ((mem_quinticFixedDomain j A).mp hA) ((mem_quinticFixedDomain j B).mp hB)
        hzero hadd hsquare hnontrivial]
      by_cases h : A=0 ∧ B=0
      · obtain ⟨rfl,rfl⟩ := h
        simp [hzero,s]
      · simp only [if_neg h,add_zero]
        dsimp [s]
        ring
    rw [hterm]
    simp_rw [Finset.sum_add_distrib]
    have hlinear : (∑ A ∈ F, ∑ B ∈ F, s^2*ψ (A*q+B*p))=
        s^2*(∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p)) := by
      simp only [Finset.mul_sum]
    have hdiag : (∑ A ∈ F, ∑ B ∈ F, if A=0 ∧ B=0 then s^4-s^2 else 0)=s^4-s^2 := by
      have hinner : ∀ A : L, (∑ B ∈ F, if A=0 ∧ B=0 then s^4-s^2 else 0)=
          if A=0 then s^4-s^2 else 0 := by
        intro A
        by_cases hA : A=0 <;> simp [hA,h0]
      simp_rw [hinner]
      simp [h0]
    rw [hlinear,hdiag]
  have hsum : (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p))=
      if p=0 ∧ q=0 then s^2 else 0 := by
    have h := quinticFixed_double_character_sum ψ j q p hcard hq hp hzero hadd
      hsquare hnontrivial
    change _ = _ at h
    change (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p))=
      if q=0 ∧ p=0 then (F.card : ℂ)^2 else 0 at h
    rw [hfc] at h
    simpa only [and_comm] using h
  change (∑ A ∈ F, ∑ B ∈ F, ψ (A*q+B*p)*quinticGauss ψ j A B)=
    (F.card : ℂ)^2*(quinticCoeffCount j p q : ℂ) at hfourier
  rw [he,hsum,hfc] at hfourier
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  change _=s^2-1+(if p=0 ∧ q=0 then s^2 else 0)
  apply (mul_left_cancel₀ (pow_ne_zero 2 hs))
  by_cases h : p=0 ∧ q=0
  · rw [if_pos h] at hfourier ⊢
    linear_combination -hfourier
  · rw [if_neg h] at hfourier ⊢
    linear_combination -hfourier

end QuinticDistribution
end ApnRigidity
