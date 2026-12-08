import ApnRigidity.NormCharacter

open scoped BigOperators Classical

namespace ApnRigidity

section TraceZeroDiscrepancy
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- At each nonzero trace-zero mask the cubic relation depends only
on the actual extension-field cubic class. -/
theorem traceZeroWalsh_cube (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (a : L) (ha : a ∈ traceZeroNonzero j) :
    (traceZeroWalsh ψ j a)^3=
      (if χ a=1 then 4 else 1)*(4 : ℂ)^j*traceZeroWalsh ψ j a := by
  classical
  let N := quinticN (4^j) a
  let p := quinticE2 (4^j) a
  let q := quinticE3 (4^j) a
  let χK : K → ℂ := fun t => χ (i t)
  let ψK : K → ℂ := fun t => ψ (i t)
  have ha0 := ((mem_traceZeroNonzero j a).mp ha).1
  have hN : N≠0 := quinticN_ne_zero _ a ha0
  have hNf : N^(4^j)=N := quinticN_fixed j a hL
  have hpf : p^(4^j)=p := quinticE2_fixed j a hL
  have hc : (1/N : L) ∈ quinticFixedDomain j := by
    apply (mem_quinticFixedDomain j _).mpr
    rw [div_pow,one_pow,hNf]
  have hd : p/N ∈ quinticFixedDomain j := by
    apply (mem_quinticFixedDomain j _).mpr
    rw [div_pow,hpf,hNf]
  rw [quinticFixedDomain_image i j hj hK] at hc hd
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hc
  obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hd
  have hc0 : c≠0 := by
    intro hz
    rw [hz,map_zero] at hc
    exact div_ne_zero one_ne_zero hN hc.symm
  have hχc : χK c=χ a := by
    dsimp [χK]
    rw [hc,cubic_character_div χ hχ0 hmul hcube,cubic_character_one χ hcube,
      one_mul,quinticNorm_character χ hχ0 hmul hcube]
    rw [← pow_mul]
    exact character_four_eq χ hχ0 hmul hcube a
  have hχ0K : χK 0=0 := by simp [χK,hχ0]
  have hmK : ∀ x y, χK (x*y)=χK x*χK y := by
    intro x y
    simp [χK,map_mul,hmul]
  have hcK : ∀ x : K, x≠0 → χK (x^3)=1 := by
    intro x hx
    dsimp [χK]
    rw [map_pow]
    exact hcube _ ((map_ne_zero i).2 hx)
  have hnK : ∃ t : K, t≠0 ∧ χK t≠1 :=
    quintic_character_restriction_nontrivial i χ j hj hK hL hχ0 hmul hcube hn
  have hzK : ψK 0=1 := by simp [ψK,hzero]
  have haK : ∀ x y, ψK (x+y)=ψK x*ψK y := by
    intro x y
    simp [ψK,map_add,hadd]
  have hsK : ∀ x, ψK (x^2)=ψK x := by
    intro x
    simp [ψK,map_pow,hsquare]
  have hpK : ∃ t, ψK t≠1 :=
    quintic_restriction_nontrivial i ψ j hj hK hL hzero hadd hsquare hψnontrivial
  have he : traceZeroWalsh ψ j a=ψ (q/N)*goldW ψK c d := by
    unfold traceZeroWalsh goldW
    rw [quinticFixed_sum_transport i j _ hj hK,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [ψK]
    rw [map_add,map_mul,map_mul,map_pow,hc,hd,← hadd]
    congr 1
    change ((i x)^3+p*i x+q)/N=q/N+(1/N*(i x)^3+p/N*i x)
    ring
  have hphase : (ψ (q/N))^2=1 := by
    rw [pow_two,← hadd,add_self_charTwo,hzero]
  have hg := goldW_cube_character χK ψK hχ0K hmK hcK hnK hzK haK hsK hpK
    ω c d hω hc0
  rw [hχc,hK,Nat.cast_pow] at hg
  norm_num at hg
  rw [he,mul_pow,hg]
  by_cases haχ : χ a=1
  · simp only [if_pos haχ]
    linear_combination ψ (q/N)*(4 : ℂ)*(4 : ℂ)^j*goldW ψK c d*hphase
  · simp only [if_neg haχ]
    linear_combination ψ (q/N)*(4 : ℂ)^j*goldW ψK c d*hphase

/-- Write the cubic discrepancy without a cube/noncube case split.
Only the two cubic characters and a constant remain. -/
theorem traceZeroWalsh_discrepancy_point (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (a : L) (ha : a ∈ traceZeroNonzero j) :
    (traceZeroWalsh ψ j a)^3-4*(4 : ℂ)^j*traceZeroWalsh ψ j a=
      (4 : ℂ)^j*(χ a+(χ a)^2-2)*traceZeroWalsh ψ j a := by
  rw [traceZeroWalsh_cube i χ ψ j hj hK hL hχ0 hmul hcube hn
    hzero hadd hsquare hψnontrivial ω hω a ha]
  have hp := cubic_character_pair_indicator χ hχ0 hmul hcube a
  have ha0 := ((mem_traceZeroNonzero j a).mp ha).1
  rw [if_neg ha0] at hp
  by_cases h : χ a=1
  · rw [if_pos h,h,one_pow]
    ring
  · rw [if_neg h] at hp ⊢
    linear_combination -(4 : ℂ)^j*traceZeroWalsh ψ j a*hp

/-- The nontrivial twisted trace-zero discrepancy, evaluated using
only first moments and the radical cubic identity. -/
theorem traceZeroWalsh_twisted_discrepancy (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ a ∈ (traceZeroNonzero j : Finset L),
      χ a*((traceZeroWalsh ψ j a)^3-4*(4 : ℂ)^j*traceZeroWalsh ψ j a))=
      -(4 : ℂ)^j*(((4 : ℂ)^j)^2-1)*gaussSign j := by
  classical
  let V : Finset L := traceZeroNonzero j
  let s : ℂ := (4 : ℂ)^j
  let W : L → ℂ := traceZeroWalsh ψ j
  have he :
      (∑ a ∈ V, χ a*(W a^3-4*s*W a))=
      ∑ a ∈ V, s*((χ a)^2*W a+W a-2*(χ a*W a)) := by
    apply Finset.sum_congr rfl
    intro a ha
    change χ a*((traceZeroWalsh ψ j a)^3-4*(4 : ℂ)^j*traceZeroWalsh ψ j a)=_
    rw [traceZeroWalsh_discrepancy_point i χ ψ j hj hK hL hχ0 hmul hcube hn
      hzero hadd hsquare hψnontrivial ω hω a ha]
    have h3 := character_value_cube χ hmul hcube a
      ((mem_traceZeroNonzero j a).mp ha).1
    dsimp [s,W]
    linear_combination (4 : ℂ)^j*traceZeroWalsh ψ j a*h3
  change (∑ a ∈ V, χ a*(W a^3-4*s*W a))=_
  rw [he,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have h1 := traceZeroWalsh_actual_twist i χ ψ j hj hK hL hχ0 hmul hcube hn
    hzero hadd hsquare hψnontrivial ω hω
  have h2 := traceZeroWalsh_square_twist i χ ψ j hj hK hL hχ0 hmul hcube hn
    hzero hadd hsquare hψnontrivial ω hω
  have h0 := traceZeroWalsh_untwisted_first i χ ψ j hj hK hL hχ0 hmul hcube
    (quintic_character_restriction_nontrivial i χ j hj hK hL hχ0 hmul hcube hn)
    hzero hadd hsquare hψnontrivial ω hω
  change (∑ a ∈ V, χ a*W a)=_ at h1
  change (∑ a ∈ V, (χ a)^2*W a)=_ at h2
  change (∑ a ∈ V, W a)=0 at h0
  rw [h1,h2,h0]
  dsimp [s]
  ring

end TraceZeroDiscrepancy
end ApnRigidity
