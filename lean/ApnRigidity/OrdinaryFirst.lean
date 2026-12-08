import ApnRigidity.OrdinaryConstant
import ApnRigidity.WeightedAxis

open scoped BigOperators Classical

namespace ApnRigidity

section OrdinaryFirst
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

noncomputable def ordinaryWeighted_test (χ ψ : L → ℂ) (j : ℕ) (P : ℂ → ℂ) : ℂ :=
  ∑ z ∈ (ordinaryCoordinateDomain j : Finset L),
    (χ (1+quinticT (4^j) z))^2*
      ψ (quinticE2 (4^j) z+(1+quinticT (4^j) z))*
      P (fixedKl ψ j (quinticN (4^j) z/(1+quinticT (4^j) z)))

theorem ordinaryWeighted_test_as_normTrace (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5) (P : ℂ → ℂ) :
    ordinaryWeighted_test χ ψ j P=
      normTraceWeighted (fun x : K => ψ (i x)) (fun x : K => (χ (i x))^2)
        (fun k : K => P
          (ordinaryKl (fun x : K => ψ (i x)) k))
        (baseQuinticT i j hj hK hL) (baseQuinticN i j hj hK hL)
        (baseQuinticE2 i j hj hK hL) := by
  classical
  unfold ordinaryWeighted_test ordinaryCoordinateDomain normTraceWeighted
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨ht,hn,he⟩ := baseQuintic_coordinates i j hj hK hL z
  let T := baseQuinticT i j hj hK hL z
  let N := baseQuinticN i j hj hK hL z
  let E := baseQuinticE2 i j hj hK hL z
  change i T=quinticT (4^j) z at ht
  change i N=quinticN (4^j) z at hn
  change i E=quinticE2 (4^j) z at he
  have hN0 : N=0 ↔ z=0 := by
    constructor
    · intro h
      by_contra hz
      have hh := quinticN_ne_zero (4^j) z hz
      rw [h,map_zero] at hn
      exact hh hn.symm
    · intro hz
      apply i.injective
      rw [map_zero,hn,hz,quinticN_zero]
  have hu : i (1+T)=1+quinticT (4^j) z := by rw [map_add,map_one,ht]
  have hU0 : 1+T=0 ↔ quinticT (4^j) z=1 := by
    constructor
    · intro h
      rw [h,map_zero] at hu
      have hh := congrArg (fun x : L => x+1) hu.symm
      change (1+quinticT (4^j) z)+1=0+1 at hh
      rw [zero_add,add_comm 1 (quinticT (4^j) z),add_assoc,add_self_charTwo,add_zero] at hh
      exact hh
    · intro h
      apply i.injective
      rw [hu,h,add_self_charTwo,map_zero]
  have hdomain : (quinticT (4^j) z≠1 ∧ z≠0) ↔ (N≠0 ∧ 1+T≠0) := by
    constructor
    · rintro ⟨hT,hz⟩
      exact ⟨fun h => hz (hN0.mp h),fun h => hT (hU0.mp h)⟩
    · rintro ⟨hN,hU⟩
      exact ⟨fun h => hU (hU0.mpr h),fun h => hN (hN0.mpr h)⟩
  change (if quinticT (4^j) z≠1 ∧ z≠0 then
    (χ (1+quinticT (4^j) z))^2*ψ (quinticE2 (4^j) z+(1+quinticT (4^j) z))*
      P
        (fixedKl ψ j (quinticN (4^j) z/(1+quinticT (4^j) z))) else 0)=
    (if N≠0 ∧ 1+T≠0 then
      (χ (i (1+T)))^2*ψ (i (E+(1+T)))*
        P
          (ordinaryKl (fun x : K => ψ (i x)) (N/(1+T))) else 0)
  by_cases h : quinticT (4^j) z≠1 ∧ z≠0
  · rw [if_pos h,if_pos (hdomain.mp h),← fixedKl_transport i ψ j hj hK,
      map_add i E (1+T),map_div₀ i N (1+T),he,hn,hu]
  · rw [if_neg h,if_neg (fun h' => h (hdomain.mpr h'))]


/-- The first normalized ordinary twisted moment is obtained directly
from the actual output Walsh first moment and the trace-zero slice. -/
theorem ordinaryWeighted_first (i : K →+* L)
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
    ordinaryWeighted_test χ ψ j id=(4 : ℂ)^j+1-((4 : ℂ)^j)^2*gaussSign j := by
  classical
  let s : ℂ := (4 : ℂ)^j
  let g := gaussSign j
  let f : L → ℂ := fun a => χ a*normalizedOutputWalsh ψ j a
  have hf0 : f 0=0 := by simp [f,hχ0]
  have htotal : (∑ a : L, f a)= -g := by
    have hs : s≠0 := pow_ne_zero _ (by norm_num)
    have hG := gaussSum_quintic_sign χ ψ j hL hχ0 hmul hcube hn
      hzero hadd hsquare hψnontrivial
    change gaussSumK χ ψ=(4 : ℂ)^(2*j)*g at hG
    rw [Nat.mul_comm 2 j,pow_mul] at hG
    have he : ∀ a : L, f a=(χ a*outputWalsh ψ (4^j) a)/s^2 := by
      intro a
      unfold f normalizedOutputWalsh
      ring
    simp_rw [he,div_eq_mul_inv]
    rw [← Finset.sum_mul,outputWalsh_twisted_first χ ψ j hj hL hχ0 hmul hcube hn
      hzero hadd hψnontrivial,hG]
    change -(s^2*g)*(s^2)⁻¹= -g
    field_simp [hs]
  have hV : (∑ a ∈ (traceZeroNonzero j : Finset L), f a)=(s^2-1)*g := by
    calc
      _=∑ a ∈ (traceZeroNonzero j : Finset L), χ a*traceZeroWalsh ψ j a := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha0,ht⟩ := (mem_traceZeroNonzero j a).mp ha
        unfold f
        rw [htrace a ha0 ht]
      _=_ := traceZeroWalsh_actual_twist i χ ψ j hj hK hL
        hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω
  have h1 : f 1= -(s+1) := by
    unfold f
    rw [cubic_character_one χ hcube,one_mul,hone]
  have hO : (∑ a ∈ (ordinaryMaskDomain j : Finset L), f a)=
      ordinaryWeighted_test χ ψ j id := by
    unfold ordinaryWeighted_test
    let W : L → ℂ := fun z =>
      (χ (1+quinticT (4^j) z))^2*
        ψ (quinticE2 (4^j) z+(1+quinticT (4^j) z))*
        fixedKl ψ j (quinticN (4^j) z/(1+quinticT (4^j) z))
    change _=∑ z ∈ (ordinaryCoordinateDomain j : Finset L), W z
    rw [← ordinaryMask_reindex j hL W]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ht,ha1⟩ := (mem_ordinaryMaskDomain j a).mp ha
    have he := ordinaryMask_transport_formula j a hL ht ψ (fixedKl ψ j)
      (normalizedOutputWalsh ψ j a) (hordinary a ht ha1)
    have hc := ordinaryMask_character χ hmul hcube j a hL ht
    rw [quinticNorm_character χ hχ0 hmul hcube] at hc
    have hχ : (χ (ordinaryMaskU (4^j) a))^2=χ a := by
      rw [← hc,← pow_mul]
      exact character_four_eq χ hχ0 hmul hcube a
    unfold f
    rw [he]
    change χ a*(ψ (quinticE2 (4^j) (ordinaryMaskZ (4^j) a)+ordinaryMaskU (4^j) a)*
      fixedKl ψ j (quinticN (4^j) (ordinaryMaskZ (4^j) a)/ordinaryMaskU (4^j) a))=
      (χ (ordinaryMaskU (4^j) a))^2*
        ψ (quinticE2 (4^j) (ordinaryMaskZ (4^j) a)+ordinaryMaskU (4^j) a)*
        fixedKl ψ j (quinticN (4^j) (ordinaryMaskZ (4^j) a)/ordinaryMaskU (4^j) a)
    rw [hχ]
    ring
  have h := outputMask_partition j f hf0
  rw [htotal,hV,h1,hO] at h
  change ordinaryWeighted_test χ ψ j id=s+1-s^2*g
  linear_combination -h

end OrdinaryFirst
end ApnRigidity
