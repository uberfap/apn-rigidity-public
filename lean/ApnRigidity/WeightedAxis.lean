import ApnRigidity.WeightedOrdinary

open scoped BigOperators Classical

namespace ApnRigidity

section WeightedAxis
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- Partition the actual mask space into trace-zero nonzero,
the exceptional mask one, and ordinary masks. -/
theorem outputMask_partition (j : ℕ) (f : L → ℂ) (hf0 : f 0=0) :
    (∑ a : L, f a)=
      (∑ a ∈ (traceZeroNonzero j : Finset L), f a)+f 1+
        ∑ a ∈ (ordinaryMaskDomain j : Finset L), f a := by
  classical
  have he : ∀ a : L, f a=
      (if a∈(traceZeroNonzero j : Finset L) then f a else 0)+
      (if a=1 then f a else 0)+
      (if a∈(ordinaryMaskDomain j : Finset L) then f a else 0) := by
    intro a
    simp only [mem_traceZeroNonzero,mem_ordinaryMaskDomain]
    by_cases ha : a=0
    · subst a
      simp [hf0,quinticT_zero]
    · by_cases ha1 : a=1
      · subst a
        simp [quinticT_one]
      · by_cases ht : quinticT (4^j) a=0 <;> simp [ha,ha1,ht]
  calc
    _ = ∑ a : L, ((if a∈(traceZeroNonzero j : Finset L) then f a else 0)+
      (if a=1 then f a else 0)+
      (if a∈(ordinaryMaskDomain j : Finset L) then f a else 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact he a
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      simp only [← Finset.sum_filter]
      have hV : Finset.univ.filter (fun a : L => a∈traceZeroNonzero j)=
          traceZeroNonzero j := by ext a; simp
      have hO : Finset.univ.filter (fun a : L => a∈ordinaryMaskDomain j)=
          ordinaryMaskDomain j := by ext a; simp
      have h1 : Finset.univ.filter (fun a : L => a=1)={1} := by ext a; simp
      rw [hV,hO,h1,Finset.sum_singleton]

/-- The normalization w=s^2*kappa transforms the entire cubic
discrepancy by exactly s^6. -/
theorem normalizedOutput_discrepancy_scale (χ ψ : L → ℂ) (j : ℕ)
    (hL : Fintype.card L=(4^j)^5) :
    (∑ a : L, χ a*walshCubicDiscrepancy (Fintype.card L : ℂ)
      (outputWalsh ψ (4^j) a))=
      ((4 : ℂ)^j)^6*(∑ a : L, χ a*walshCubicDiscrepancy ((4 : ℂ)^j)
        (normalizedOutputWalsh ψ j a)) := by
  classical
  let s : ℂ := (4 : ℂ)^j
  have hs : s≠0 := pow_ne_zero _ (by norm_num)
  have hQ : (Fintype.card L : ℂ)=s^5 := by rw [hL]; push_cast; rfl
  rw [hQ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hw : outputWalsh ψ (4^j) a=s^2*normalizedOutputWalsh ψ j a := by
    unfold normalizedOutputWalsh
    change outputWalsh ψ (4^j) a=s^2*(outputWalsh ψ (4^j) a/s^2)
    field_simp [hs] <;> ring
  rw [hw]
  change χ a*walshCubicDiscrepancy (s^5) (s^2*normalizedOutputWalsh ψ j a)=
    s^6*(χ a*walshCubicDiscrepancy s (normalizedOutputWalsh ψ j a))
  unfold walshCubicDiscrepancy
  ring

/-- The full normalized cubic twist after splitting the signed Walsh
formula into its three documented cases. The only Walsh-spectrum
premises are the actual pointwise formulas. -/
theorem normalizedOutput_twisted_split (i : K →+* L)
    (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0)
    (htrace : ∀ a : L, a≠0 → quinticT (4^j) a=0 →
      normalizedOutputWalsh ψ j a=traceZeroWalsh ψ j a)
    (hone : normalizedOutputWalsh ψ j (1 : L)=-((4 : ℂ)^j+1))
    (hordinary : ∀ a : L, quinticT (4^j) a≠0 → a≠1 →
      normalizedOutputWalsh ψ j a=
        ψ (quinticE2 (4^j) a/(quinticT (4^j) a)^2+
          quinticN (4^j) a/(quinticT (4^j) a)^3)*
        fixedKl ψ j (quinticN (4^j) ((quinticT (4^j) a)^2+
          quinticN (4^j) a/a)/(quinticT (4^j) a)^12)) :
    (∑ a : L, χ a*walshCubicDiscrepancy ((4 : ℂ)^j)
      (normalizedOutputWalsh ψ j a))=
      ordinaryWeightedH χ ψ j-((4 : ℂ)^j+1)*((4 : ℂ)^j-1)^2-
        (4 : ℂ)^j*(((4 : ℂ)^j)^2-1)*gaussSign j := by
  classical
  let s : ℂ := (4 : ℂ)^j
  let f : L → ℂ := fun a => χ a*walshCubicDiscrepancy s
    (normalizedOutputWalsh ψ j a)
  have hf0 : f 0=0 := by simp [f,hχ0]
  have he := outputMask_partition j f hf0
  have hV : (∑ a ∈ (traceZeroNonzero j : Finset L), f a)=
      -s*(s^2-1)*gaussSign j := by
    calc
      _ = ∑ a ∈ (traceZeroNonzero j : Finset L),
          χ a*((traceZeroWalsh ψ j a)^3-4*s*traceZeroWalsh ψ j a) := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha0,ht⟩ := (mem_traceZeroNonzero j a).mp ha
        unfold f walshCubicDiscrepancy
        rw [htrace a ha0 ht]
      _ = _ := traceZeroWalsh_twisted_discrepancy i χ ψ j hj hK hL
        hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω
  have h1 : f 1= -(s+1)*(s-1)^2 := by
    unfold f walshCubicDiscrepancy
    rw [cubic_character_one χ hcube,one_mul,hone]
    change (-(s+1))^3-4*s*(-(s+1))=_
    ring
  have hO : (∑ a ∈ (ordinaryMaskDomain j : Finset L), f a)=
      ordinaryWeightedH χ ψ j :=
    ordinaryWeightedH_eq χ ψ j hL hχ0 hmul hcube hzero hadd hordinary
  rw [hV,h1,hO] at he
  change _=ordinaryWeightedH χ ψ j-(s+1)*(s-1)^2-s*(s^2-1)*gaussSign j
  linear_combination he

/-- Section 80(6), with the standard APN theorem and the three
pointwise signed Walsh formulas explicitly exposed. No weighted
moment or ordinary correlation evaluation is assumed. -/
theorem axisTraceGoal_iff_ordinaryWeightedH (i : K →+* L)
    (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0)
    (htrace : ∀ a : L, a≠0 → quinticT (4^j) a=0 →
      normalizedOutputWalsh ψ j a=traceZeroWalsh ψ j a)
    (hone : normalizedOutputWalsh ψ j (1 : L)=-((4 : ℂ)^j+1))
    (hordinary : ∀ a : L, quinticT (4^j) a≠0 → a≠1 →
      normalizedOutputWalsh ψ j a=
        ψ (quinticE2 (4^j) a/(quinticT (4^j) a)^2+
          quinticN (4^j) a/(quinticT (4^j) a)^3)*
        fixedKl ψ j (quinticN (4^j) ((quinticT (4^j) a)^2+
          quinticN (4^j) a/a)/(quinticT (4^j) a)^12)) :
    axisTraceGoal j χ ↔ ordinaryWeightedH χ ψ j=
      ((4 : ℂ)^j+1)*((4 : ℂ)^j-1)^2+((4 : ℂ)^j)^4+
        ((4 : ℂ)^j)^3*gaussSign j := by
  classical
  let s : ℂ := (4 : ℂ)^j
  let g := gaussSign j
  let U := ordinaryWeightedH χ ψ j
  let C := (s+1)*(s-1)^2
  let S := axisTrace (4^j) χ
  have hωL : (i ω)^2+i ω+1=0 := by
    have hh := congrArg i hω
    simpa only [map_add,map_pow,map_one,map_zero] using hh
  have hQ : (Fintype.card L : ℂ)=s^5 := by rw [hL]; push_cast; rfl
  have hG : gaussSumK χ ψ=s^2*g := by
    rw [gaussSum_quintic_sign χ ψ j hL hχ0 hmul hcube hn
      hzero hadd hsquare hψnontrivial]
    change (4 : ℂ)^(2*j)*g=s^2*g
    dsimp [s]
    rw [Nat.mul_comm 2 j,pow_mul]
  have ha := axisTrace_output_discrepancy χ ψ j hj hL hAPN hχ0 hmul hcube hn
    hzero hadd hsquare hψnontrivial (i ω) hωL
  rw [outputWalsh_untwisted_discrepancy χ ψ j hj hL hAPN hχ0 hmul hcube hn
    hzero hadd hsquare hψnontrivial (i ω) hωL,
    normalizedOutput_discrepancy_scale χ ψ j hL,
    normalizedOutput_twisted_split i χ ψ j hj hK hL hχ0 hmul hcube hn
      hzero hadd hsquare hψnontrivial ω hω htrace hone hordinary,hQ,hG] at ha
  change 2*s^5*(s^2*g)*(S-s^2*g)=
    -2*s^5*(s^5+s^2*g)+2*(s^6*(U-C-s*(s^2-1)*g)) at ha
  have he : s^7*g*(S-s^2*g)=s^6*(U-C-s^4-s^3*g) := by
    linear_combination ha/2
  have hs : s≠0 := pow_ne_zero _ (by norm_num)
  have hg : g≠0 := by unfold g gaussSign; exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  unfold axisTraceGoal
  change S=(4 : ℂ)^(2*j)*g ↔ U=C+s^4+s^3*g
  rw [Nat.mul_comm 2 j,pow_mul]
  change S=s^2*g ↔ U=C+s^4+s^3*g
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at he
    apply mul_left_cancel₀ (pow_ne_zero 6 hs)
    linear_combination -he
  · intro h
    rw [h] at he
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 7 hs) hg)
    linear_combination he

end WeightedAxis
end ApnRigidity
