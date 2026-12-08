import ApnRigidity.Section81Assembly
import ApnRigidity.MellinFamily

open scoped BigOperators Classical

namespace ApnRigidity

section ActualSection81
variable {K L I : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L] [Fintype I]

/-- The squared restriction of the original cubic character
has the exact Gauss sign and vanishing character sum. -/
theorem quintic_base_twist_values (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    let ν : K → ℂ := fun a => (χ (i a))^2
    let ψK : K → ℂ := fun a => ψ (i a)
    ν 0=0 ∧ ν 1=1 ∧ (∑ a : K, ν a)=0 ∧ gaussSumK ν ψK=gaussSign j := by
  dsimp only
  let ξ : K → ℂ := fun a => χ (i a)
  let ψK : K → ℂ := fun a => ψ (i a)
  have hz : ξ 0=0 := by simp [ξ,hχ0]
  have hm : ∀ a b, ξ (a*b)=ξ a*ξ b := by
    intro a b
    simp [ξ,map_mul,hmul]
  have hc : ∀ a, a≠0 → ξ (a^3)=1 := by
    intro a ha
    unfold ξ
    rw [map_pow]
    exact hcube _ ((map_ne_zero i).2 ha)
  have hnon := quintic_character_restriction_nontrivial i χ j hj hK hL
    hχ0 hmul hcube hn
  change ∃ a : K, a≠0 ∧ ξ a≠1 at hnon
  have hp0 : ψK 0=1 := by simp [ψK,hzero]
  have hpa : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  have hps : ∀ a, ψK (a^2)=ψK a := by
    intro a
    simp [ψK,map_pow,hsquare]
  have hpn := quintic_restriction_nontrivial i ψ j hj hK hL
    hzero hadd hsquare hψn
  change (ξ 0)^2=0 ∧ (ξ 1)^2=1 ∧
    (∑ a : K, (ξ a)^2)=0 ∧ gaussSumK (fun a => (ξ a)^2) ψK=gaussSign j
  refine ⟨by rw [hz]; norm_num,by rw [cubic_character_one ξ hc]; norm_num,?_,?_⟩
  · obtain ⟨a,ha,hna⟩ := hnon
    exact cubic_character_square_sum_zero ξ hm hc a ha hna
  · rw [gaussSum_square_character ξ ψK hm hps]
    exact gaussSum_sign ξ ψK hz hm hc hnon hp0 hpa hps hpn j hK

/-- Section 81 at the actual ordinary H sum. The entire Euler and
Fourier–Mellin reduction has been used, rather than postulating
the relation between this sum and the weighted base-field rows. -/
theorem ordinaryWeightedH_residual (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ε : K → ℂ) (η ηi : I → K → ℂ) (e : I)
    (hfam : MellinFamily η ηi e)
    (hε : IsQuadraticRefinement (fun x : K => ψ (i x)) ε)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    ordinaryWeightedH χ ψ j=
      ((4 : ℂ)^j-1)*(((4 : ℂ)^j)^2*gaussSign j-1)+
      ((4 : ℂ)^j)^2*mellinResidual (fun x : K => ψ (i x)) ε
        (fun x : K => (χ (i x))^2) η ηi e := by
  let ψK : K → ℂ := fun x => ψ (i x)
  let ν : K → ℂ := fun x => (χ (i x))^2
  let s : ℂ := (4 : ℂ)^j
  let T := baseQuinticT i j hj hK hL
  let N := baseQuinticN i j hj hK hL
  let E := baseQuinticE2 i j hj hK hL
  have hcard : (Fintype.card K : ℂ)=s := by rw [hK,Nat.cast_pow]; norm_num [s]
  have h0 : ψK 0=1 := by simp [ψK,hzero]
  have ha : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  have hs : ∀ a, ψK (a^2)=ψK a := by
    intro a
    simp [ψK,map_pow,hsquare]
  have hp : ∃ t, ψK t≠1 :=
    quintic_restriction_nontrivial i ψ j hj hK hL hzero hadd hsquare hψn
  obtain ⟨hn0,hn1,hns,hnG⟩ := quintic_base_twist_values i χ ψ j hj hK hL
    hχ0 hmul hcube hn hzero hadd hsquare hψn
  have htrace : ∀ r d, coefficientTrace ψK ε (η r) T N E d=
      eulerPower 5 (refinementA ψK ε (η r) d) (refinementB ψK ε (η r) d) := by
    intro r d
    exact coefficientTrace_quintic i j hj hK hL ψK ε (η r) d hε
      (hfam.inverse r).2.2.1 (inverseCharacter_one (η r) (ηi r) (hfam.inverse r))
      h0 ha hp
  have hR := normTraceWeighted_H_residual ψK ε ν T N E η ηi e hε hfam.inverse
    h0 ha hs hp hfam.orth hfam.trivial hfam.trivialInv hfam.sumZero hfam.sumInvZero
    hn0 hns htrace ω hω
  have hU1 := quintic_normTrace_one i ψ ν j hj hK hL hzero hadd hsquare hψn hn0
  have hone : ψ 1=1 := by
    have hh := additive_character_one ψK h0 ha hs ω hω
    simpa [ψK] using hh
  change normTraceWeighted ψK ν (fun _ => 1) T N E=s^2*gaussSumK ν ψK-ν 1*ψ 1 at hU1
  change ν 1=1 at hn1
  change gaussSumK ν ψK=gaussSign j at hnG
  rw [hn1,hnG,hone,mul_one] at hU1
  rw [hcard,hU1] at hR
  have hU := ordinaryWeightedH_as_normTrace i χ ψ j hj hK hL
  change ordinaryWeightedH χ ψ j=normTraceWeighted ψK ν
    (fun k => (ordinaryKl ψK k)^3-4*s*ordinaryKl ψK k) T N E at hU
  rw [hU,hR]

/-- The exact weighted residual target of section 81, with the
actual axis reduction as its only remaining external input. -/
theorem ordinaryWeightedH_target_iff_residual (i : K →+* L)
    (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ε : K → ℂ) (η ηi : I → K → ℂ) (e : I)
    (hfam : MellinFamily η ηi e)
    (hε : IsQuadraticRefinement (fun x : K => ψ (i x)) ε)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    ordinaryWeightedH χ ψ j=
      ((4 : ℂ)^j+1)*((4 : ℂ)^j-1)^2+((4 : ℂ)^j)^4+
        ((4 : ℂ)^j)^3*gaussSign j ↔
      mellinResidual (fun x : K => ψ (i x)) ε (fun x : K => (χ (i x))^2)
        η ηi e=((4 : ℂ)^j)^2+(4 : ℂ)^j-1+gaussSign j := by
  exact section81_residual_equiv ((4 : ℂ)^j) (gaussSign j) _ _
    (pow_ne_zero _ (by norm_num))
    (ordinaryWeightedH_residual i χ ψ j hj hK hL ε η ηi e hfam hε hχ0 hmul
      hcube hn hzero hadd hsquare hψn ω hω)


/-- The original axis conjecture is equivalent to the base-field
Mellin residual, with the three pointwise signed Walsh formulas
and standard character data kept as explicit premises. -/
theorem axisTraceGoal_iff_mellinResidual (i : K →+* L)
    (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ε : K → ℂ) (η ηi : I → K → ℂ) (e : I)
    (hfam : MellinFamily η ηi e)
    (hε : IsQuadraticRefinement (fun x : K => ψ (i x)) ε)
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
    axisTraceGoal j χ ↔
      mellinResidual (fun x : K => ψ (i x)) ε (fun x : K => (χ (i x))^2)
        η ηi e=((4 : ℂ)^j)^2+(4 : ℂ)^j-1+gaussSign j := by
  exact (axisTraceGoal_iff_ordinaryWeightedH i χ ψ j hj hK hL hAPN hχ0 hmul
    hcube hn hzero hadd hsquare hψnontrivial ω hω htrace hone hordinary).trans
    (ordinaryWeightedH_target_iff_residual i χ ψ j hj hK hL ε η ηi e hfam hε
      hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω)

end ActualSection81
end ApnRigidity
