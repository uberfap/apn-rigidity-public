import ApnRigidity.FourierMellinInversion
import ApnRigidity.WeightedOrdinary

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section QuinticMellinAssembly
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- These three maps use the genuine descended orbit polynomial,
rather than arbitrary representatives for the fixed-field values. -/
noncomputable def baseQuinticT (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) : K := eulerCoeff1 (quinticBasePoly i j hj hK hL z)

noncomputable def baseQuinticN (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) : K := (quinticBasePoly i j hj hK hL z).coeff 0

noncomputable def baseQuinticE2 (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) : K := eulerCoeff2 (quinticBasePoly i j hj hK hL z)

theorem baseQuintic_coordinates (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) :
    i (baseQuinticT i j hj hK hL z)=quinticT (4^j) z ∧
    i (baseQuinticN i j hj hK hL z)=quinticN (4^j) z ∧
    i (baseQuinticE2 i j hj hK hL z)=quinticE2 (4^j) z := by
  obtain ⟨hm,hd,hmap⟩ := quinticBasePoly_spec i j hj hK hL z
  refine ⟨?_,?_,?_⟩
  · unfold baseQuinticT
    rw [eulerCoeff1_of_degree _ 5 (by decide) hd,← Polynomial.coeff_map,hmap,
      ← eulerCoeff1_of_degree _ 5 (by decide) (quinticOrbitPoly_degree (4^j) z),
      quinticOrbitPoly_first]
  · unfold baseQuinticN
    rw [← Polynomial.coeff_map,hmap,quinticOrbitPoly_constant]
  · unfold baseQuinticE2
    rw [eulerCoeff2_of_degree _ 5 (by decide) hd,← Polynomial.coeff_map,hmap,
      ← eulerCoeff2_of_degree _ 5 (by decide) (quinticOrbitPoly_degree (4^j) z),
      quinticOrbitPoly_second]

/-- The extension trace in FourierMellinInversion is exactly the
logarithmic coefficient for these actual coordinate maps. -/
theorem coefficientTrace_quintic (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ψ ε η : K → ℂ) (d : K)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b) (hη1 : η 1=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    coefficientTrace ψ ε η (baseQuinticT i j hj hK hL)
      (baseQuinticN i j hj hK hL) (baseQuinticE2 i j hj hK hL) d=
      eulerPower 5 (refinementA ψ ε η d) (refinementB ψ ε η d) := by
  unfold coefficientTrace
  change (∑ z : L, eulerPolynomialWeight ψ ε η d
    (quinticBasePoly i j hj hK hL z))=_
  rw [quinticBasePoly_sum_logCoeff i j hj hK hL,
    euler_log_five ψ ε η d hε hη hη1 hzero hadd hn]
  rfl

theorem inverseCharacter_one (η ηi : K → ℂ) (hη : IsInverseCharacterPair η ηi) :
    η 1=1 := by
  obtain ⟨_,_,hm,_,hi⟩ := hη
  have hn : η 1≠0 := by
    intro hz
    have h := hi 1 one_ne_zero
    rw [hz,zero_mul] at h
    norm_num at h
  have he := hm 1 1
  rw [one_mul] at he
  apply mul_left_cancel₀ hn
  linear_combination -he

/-- Transport the actual Kloosterman kernel to the embedded K. -/
theorem fixedKl_transport (i : K →+* L) (ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (a : K) :
    fixedKl ψ j (i a)=ordinaryKl (fun x : K => ψ (i x)) a := by
  classical
  unfold fixedKl ordinaryKl
  rw [fixedNonzero_sum_transport i j _ hj hK]
  apply Finset.sum_congr rfl
  intro x _
  change ψ (i x+i a/i x)=ψ (i (x+a/x))
  rw [map_add,map_div₀]

/-- The ordinary weighted expression of section 80 is literally
the norm/trace distribution of section 81 at the cubic-discrepancy
test function H. No identification of independent fields is assumed. -/
theorem ordinaryWeightedH_as_normTrace (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5) :
    ordinaryWeightedH χ ψ j=
      normTraceWeighted (fun x : K => ψ (i x)) (fun x : K => (χ (i x))^2)
        (fun k : K => walshCubicDiscrepancy ((4 : ℂ)^j)
          (ordinaryKl (fun x : K => ψ (i x)) k))
        (baseQuinticT i j hj hK hL) (baseQuinticN i j hj hK hL)
        (baseQuinticE2 i j hj hK hL) := by
  classical
  unfold ordinaryWeightedH ordinaryCoordinateDomain normTraceWeighted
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
      walshCubicDiscrepancy ((4 : ℂ)^j)
        (fixedKl ψ j (quinticN (4^j) z/(1+quinticT (4^j) z))) else 0)=
    (if N≠0 ∧ 1+T≠0 then
      (χ (i (1+T)))^2*ψ (i (E+(1+T)))*
        walshCubicDiscrepancy ((4 : ℂ)^j)
          (ordinaryKl (fun x : K => ψ (i x)) (N/(1+T))) else 0)
  by_cases h : quinticT (4^j) z≠1 ∧ z≠0
  · rw [if_pos h,if_pos (hdomain.mp h),← fixedKl_transport i ψ j hj hK,
      map_add i E (1+T),map_div₀ i N (1+T),he,hn,hu]
  · rw [if_neg h,if_neg (fun h' => h (hdomain.mpr h'))]

/-- Equation (5) with the actual quintic Euler trace and the
actual ordinary weighted Kloosterman sum. The refinement and the
finite character orthogonality are explicit standard-law premises. -/
theorem ordinaryWeightedH_fourier_mellin {I : Type*} [Fintype I]
    (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ε : K → ℂ) (η ηi : I → K → ℂ)
    (hε : IsQuadraticRefinement (fun x : K => ψ (i x)) ε)
    (hη : ∀ r, IsInverseCharacterPair (η r) (ηi r))
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ r : I, η r a*ηi r b)=if a=b then (Fintype.card K : ℂ)-1 else 0) :
    let ψK : K → ℂ := fun x => ψ (i x)
    let ν : K → ℂ := fun x => (χ (i x))^2
    let H : K → ℂ := fun k => walshCubicDiscrepancy ((4 : ℂ)^j) (ordinaryKl ψK k)
    (∑ r : I, mellinTransform (ηi r) H*
      (∑ d : K, ψK d*eulerPower 5 (refinementA ψK ε (η r) d)
        (refinementB ψK ε (η r) d)*
        refinementA ψK (fun x => ε x*ψK x) (fun x => ηi r x*ν x) d))=
      (Fintype.card K : ℂ)*ε 1*((Fintype.card K : ℂ)-1)*ordinaryWeightedH χ ψ j := by
  dsimp only
  let ψK : K → ℂ := fun x => ψ (i x)
  let ν : K → ℂ := fun x => (χ (i x))^2
  let H : K → ℂ := fun k => walshCubicDiscrepancy ((4 : ℂ)^j) (ordinaryKl ψK k)
  have hz : ψK 0=1 := by simp [ψK,hzero]
  have ha : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  have hs : ∀ a, ψK (a^2)=ψK a := by
    intro a
    simp [ψK,map_pow,hsquare]
  have hp : ∃ t, ψK t≠1 :=
    quintic_restriction_nontrivial i ψ j hj hK hL hzero hadd hsquare hn
  have hh := normTraceWeighted_fourier_mellin ψK ε ν H
    (baseQuinticT i j hj hK hL) (baseQuinticN i j hj hK hL)
    (baseQuinticE2 i j hj hK hL) η ηi hε hη hz ha hs hp horth
  have htrace : ∀ r d, coefficientTrace ψK ε (η r)
      (baseQuinticT i j hj hK hL) (baseQuinticN i j hj hK hL)
      (baseQuinticE2 i j hj hK hL) d=
      eulerPower 5 (refinementA ψK ε (η r) d) (refinementB ψK ε (η r) d) := by
    intro r d
    exact coefficientTrace_quintic i j hj hK hL ψK ε (η r) d hε (hη r).2.2.1
      (inverseCharacter_one (η r) (ηi r) (hη r)) hz ha hp
  simp_rw [htrace] at hh
  have hU := ordinaryWeightedH_as_normTrace i χ ψ j hj hK hL
  change ordinaryWeightedH χ ψ j=normTraceWeighted ψK ν H
    (baseQuinticT i j hj hK hL) (baseQuinticN i j hj hK hL)
    (baseQuinticE2 i j hj hK hL) at hU
  rw [← hU] at hh
  exact hh

end QuinticMellinAssembly
end ApnRigidity
