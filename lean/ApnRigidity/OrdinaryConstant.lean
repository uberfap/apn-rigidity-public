import ApnRigidity.QuinticMellinAssembly
import ApnRigidity.KloostermanMoments

open scoped BigOperators Classical

namespace ApnRigidity

section OrdinaryConstant
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- Every trace fibre has the same second-elementary-coefficient
phase sum. Translation by its embedded trace preserves e2. -/
theorem quintic_trace_fiber_phase (i : K →+* L) (ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1) (a : K) :
    (∑ z ∈ (Finset.univ : Finset L).filter
      (fun z => baseQuinticT i j hj hK hL z=a),
      ψ (quinticE2 (4^j) z))=((4 : ℂ)^j)^2 := by
  classical
  let V : Finset L := traceZeroDomain j
  let F : Finset L := Finset.univ.filter (fun z : L => baseQuinticT i j hj hK hL z=a)
  let t := i a
  have ht : t^(4^j)=t := by
    dsimp [t]
    rw [← map_pow,← hK,FiniteField.pow_card]
  have htrace : ∀ z : L, baseQuinticT i j hj hK hL z=a ↔ quinticT (4^j) z=t := by
    intro z
    have h := (baseQuintic_coordinates i j hj hK hL z).1
    constructor
    · intro he
      rw [he] at h
      exact h.symm
    · intro he
      apply i.injective
      rw [h,he]
  have he : (∑ z ∈ F, ψ (quinticE2 (4^j) z))=
      ∑ v ∈ V, ψ (quinticE2 (4^j) v) := by
    symm
    apply Finset.sum_bij (fun v _ => v+t)
    · intro v hv
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(htrace _).mpr ?_⟩
      rw [quinticT_add,(mem_traceZeroDomain j v).mp hv,
        quinticT_fixed_scalar _ t ht,zero_add]
    · intro v _ w _ h
      exact add_right_cancel h
    · intro z hz
      have hz' := (htrace z).mp (Finset.mem_filter.mp hz).2
      refine ⟨z+t,(mem_traceZeroDomain j _).mpr ?_,?_⟩
      · rw [quinticT_add,hz',quinticT_fixed_scalar _ t ht,add_self_charTwo]
      · rw [add_assoc,add_self_charTwo,add_zero]
    · intro v _
      rw [quinticE2_translate j v t ht]
  change (∑ z ∈ F, ψ (quinticE2 (4^j) z))=_
  rw [he]
  have hg := quinticGauss_value i ψ j (0 : L) 1 hj hK hL
    (zero_pow (pow_ne_zero _ (by decide : (4 : ℕ)≠0))) (one_pow _)
    hzero hadd hsquare hn
  rw [quinticGauss_symmetric ψ j 0 1
    (zero_pow (pow_ne_zero _ (by decide : (4 : ℕ)≠0))) hzero hadd hsquare] at hg
  simpa only [zero_mul,one_mul,zero_add,one_ne_zero,and_false,if_false] using hg

/-- Summing a function of trace against the e2 phase factors
through the actual trace fibres, with the factor s². -/
theorem quintic_trace_phase_sum (i : K →+* L) (ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1) (f : K → ℂ) :
    (∑ z : L, f (baseQuinticT i j hj hK hL z)*ψ (quinticE2 (4^j) z))=
      ((4 : ℂ)^j)^2*(∑ a : K, f a) := by
  classical
  let T := baseQuinticT i j hj hK hL
  let w : L → ℂ := fun z => f (T z)*ψ (quinticE2 (4^j) z)
  have he : (∑ z : L,w z)=∑ a : K, ∑ z ∈ (Finset.univ : Finset L).filter
      (fun z => T z=a), w z :=
    (Finset.sum_fiberwise_of_maps_to (fun z (_ : z∈(Finset.univ : Finset L)) =>
      Finset.mem_univ (T z)) w).symm
  change (∑ z : L,w z)=_
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hs : (∑ z ∈ (Finset.univ : Finset L).filter (fun z => T z=a), w z)=
      ∑ z ∈ (Finset.univ : Finset L).filter (fun z => T z=a),
        f a*ψ (quinticE2 (4^j) z) := by
    apply Finset.sum_congr rfl
    intro z hz
    unfold w
    rw [(Finset.mem_filter.mp hz).2]
  rw [hs,← Finset.mul_sum,quintic_trace_fiber_phase i ψ j hj hK hL
    hzero hadd hsquare hn a,mul_comm]

/-- Exact trivial Mellin mode for any weight extended by zero.
It includes the boundary correction at z=0. -/
theorem quintic_normTrace_one (i : K →+* L) (ψ : L → ℂ) (ν : K → ℂ)
    (j : ℕ) (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1)
    (hν0 : ν 0=0) :
    normTraceWeighted (fun x : K => ψ (i x)) ν (fun _ => 1)
      (baseQuinticT i j hj hK hL) (baseQuinticN i j hj hK hL)
      (baseQuinticE2 i j hj hK hL)=
      ((4 : ℂ)^j)^2*gaussSumK ν (fun x : K => ψ (i x))-ν 1*ψ 1 := by
  classical
  let T := baseQuinticT i j hj hK hL
  let N := baseQuinticN i j hj hK hL
  let E := baseQuinticE2 i j hj hK hL
  let ψK : K → ℂ := fun x => ψ (i x)
  let f : K → ℂ := fun a => ν (1+a)*ψK (1+a)
  have hT0 : T 0=0 := by
    apply i.injective
    rw [map_zero]
    exact (baseQuintic_coordinates i j hj hK hL (0 : L)).1.trans (quinticT_zero j)
  have hE0 : E 0=0 := by
    apply i.injective
    rw [map_zero]
    have h := (baseQuintic_coordinates i j hj hK hL (0 : L)).2.2
    have hs : (4 : ℕ)^j≠0 := pow_ne_zero _ (by decide)
    simpa [quinticE2,zero_pow hs,zero_pow (pow_ne_zero 2 hs),
      zero_pow (pow_ne_zero 3 hs),zero_pow (pow_ne_zero 4 hs)] using h
  have hN0 : ∀ z : L, N z=0 ↔ z=0 := by
    intro z
    have h := (baseQuintic_coordinates i j hj hK hL z).2.1
    change i (N z)=quinticN (4^j) z at h
    constructor
    · intro he
      by_contra hz
      rw [he,map_zero] at h
      exact quinticN_ne_zero _ z hz h.symm
    · intro he
      apply i.injective
      rw [map_zero,h,he,quinticN_zero]
  have hpoint : ∀ z : L,
      (if N z≠0 ∧ 1+T z≠0 then ν (1+T z)*ψK (E z+(1+T z))*1 else 0)=
        f (T z)*ψ (quinticE2 (4^j) z)-
          (if z=0 then ν 1*ψ 1 else 0) := by
    intro z
    by_cases hz : z=0
    · subst z
      have hN := (hN0 0).mpr rfl
      have hs : (4 : ℕ)^j≠0 := pow_ne_zero _ (by decide)
      simp [hN,hT0,hE0,f,ψK,hzero,quinticE2,zero_pow hs,
        zero_pow (pow_ne_zero 2 hs),zero_pow (pow_ne_zero 3 hs),
        zero_pow (pow_ne_zero 4 hs)]
    · have hN : N z≠0 := fun h => hz ((hN0 z).mp h)
      by_cases hu : 1+T z=0
      · simp [hu,hν0,hz,f]
      · rw [if_pos ⟨hN,hu⟩,if_neg hz,sub_zero,mul_one]
        unfold f ψK
        rw [map_add,hadd,(baseQuintic_coordinates i j hj hK hL z).2.2]
        ring
  unfold normTraceWeighted
  change (∑ z : L, if N z≠0 ∧ 1+T z≠0 then ν (1+T z)*ψK (E z+(1+T z))*1 else 0)=_
  simp_rw [hpoint,Finset.sum_sub_distrib]
  rw [quintic_trace_phase_sum i ψ j hj hK hL hzero hadd hsquare hn f]
  have hsum : (∑ a : K, f a)=gaussSumK ν ψK := by
    unfold f gaussSumK
    have h := Equiv.sum_comp (translationEquivOC (1 : K)) (fun a : K => ν a*ψK a)
    simpa only [add_comm] using h
  rw [hsum]
  simp [ψK]

end OrdinaryConstant
end ApnRigidity
