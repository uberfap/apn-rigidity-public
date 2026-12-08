import ApnRigidity.SixthAssembly
import ApnRigidity.RefinementExistence
import ApnRigidity.MellinExistence
import ApnRigidity.OriginCount
import ApnRigidity.HorizontalCount

open scoped BigOperators Classical

namespace ApnRigidity

section AxisTheorem
variable {K L I : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L] [Fintype I]

/-- End-to-end axis-character theorem under the explicit signed
Walsh and APN inputs and standard auxiliary character data.
All character moments and the terminal correlation are internal
theorems. Existence of the auxiliary refinement and full Mellin
family remains a separate standard-algebra task. -/
theorem axisTraceGoal_of_signedWalsh (i : K →+* L)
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
    axisTraceGoal j χ := by
  apply (axisTraceGoal_iff_mellinResidual i χ ψ j hj hK hL ε η ηi e hfam hε
    hAPN hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω htrace hone hordinary).mpr
  let ψK : K → ℂ := fun a => ψ (i a)
  let ν : K → ℂ := fun a => (χ (i a))^2
  have hν0 : ν 0=0 := by simp [ν,hχ0]
  have hνm : ∀ a b, ν (a*b)=ν a*ν b := by
    intro a b
    simp [ν,map_mul,hmul,mul_pow]
  have hνc : ∀ a : K, a≠0 → ν (a^3)=1 := by
    intro a ha
    unfold ν
    rw [map_pow,hcube _ ((map_ne_zero i).2 ha),one_pow]
  have hνn : ∃ a : K, a≠0 ∧ ν a≠1 := by
    obtain ⟨a,ha,hn'⟩ := quintic_character_restriction_nontrivial i χ j hj hK hL
      hχ0 hmul hcube hn
    refine ⟨a,ha,?_⟩
    intro h
    change (χ (i a))^2=1 at h
    apply hn'
    have h3 := character_value_cube χ hmul hcube (i a) ((map_ne_zero i).2 ha)
    linear_combination h3-χ (i a)*h
  have hp0 : ψK 0=1 := by simp [ψK,hzero]
  have hpa : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  have hps : ∀ a, ψK (a^2)=ψK a := by
    intro a
    simp [ψK,map_pow,hsquare]
  have hpn : ∃ t, ψK t≠1 :=
    quintic_restriction_nontrivial i ψ j hj hK hL hzero hadd hsquare hψnontrivial
  have hG := gaussSum_sign ν ψK hν0 hνm hνc hνn hp0 hpa hps hpn j hK
  have hcard : (Fintype.card K : ℂ)=(4 : ℂ)^j := by
    rw [hK,Nat.cast_pow]
    norm_num
  change mellinResidual ψK ε ν η ηi e=((4 : ℂ)^j)^2+(4 : ℂ)^j-1+gaussSign j
  rw [mellinResidual_value ψK ε ν η ηi e hfam hε hν0 hνm hνc hνn
    hp0 hpa hps hpn ω hω,hcard,hG]

/-- End-to-end axis goal with both auxiliary character constructions
internal. The standard APN and signed Walsh formulas remain explicit
mathematical inputs. -/
theorem axisTraceGoal_of_externalWalsh (i : K →+* L)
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
    axisTraceGoal j χ := by
  classical
  let ψK : K → ℂ := fun a => ψ (i a)
  have hp0 : ψK 0=1 := by simp [ψK,hzero]
  have hpa : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  obtain ⟨ε,hε⟩ := quadraticRefinement_exists ψK hp0 hpa
  let n := Nat.card Kˣ
  have hn0 : n≠0 := by
    dsimp [n]
    exact Nat.ne_of_gt Nat.card_pos
  letI : NeZero n := ⟨hn0⟩
  obtain ⟨η,ηi,hfam⟩ := mellinFamily_exists (K:=K) n rfl
  exact axisTraceGoal_of_signedWalsh i χ ψ j hj hK hL ε η ηi 0 hfam hε
    hAPN hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω htrace hone hordinary

/-- Actual origin-axis exclude multiplicity, with the auxiliary
character constructions and sixfold unordered counting internal. -/
theorem originAxisMultiplicity_of_externalWalsh (i : K →+* L)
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
    6*((originAxisTriples (L:=L) (4^j)).card : ℂ)=
      ((4 : ℂ)^j)^5-2+2*(4 : ℂ)^(2*j)*gaussSign j := by
  have hgoal := axisTraceGoal_of_externalWalsh i χ ψ j hj hK hL
    hAPN hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω htrace hone hordinary
  have hωL : (i ω)^2+i ω+1=0 := by
    have hh := congrArg i hω
    simpa only [map_add,map_pow,map_one,map_zero] using hh
  exact originAxisTriples_of_trace χ j hj hL hAPN hχ0 hmul hcube hn (i ω) hωL hgoal

/-- Both even-dimensional Dobbertin axis equalities, for the actual
unordered graph triples. No moment evaluation is an explicit premise. -/
theorem dobbertinAxisMultiplicity_of_externalWalsh (i : K →+* L)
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
    let M : ℂ := (((4 : ℂ)^j)^5-2+2*(4 : ℂ)^(2*j)*gaussSign j)/6
    ((originAxisTriples (L:=L) (4^j)).card : ℂ)=M ∧
      ((horizontalAxisTriples (L:=L) (4^j)).card : ℂ)=M := by
  dsimp only
  have hωL : (i ω)^2+i ω+1=0 := by
    have hh := congrArg i hω
    simpa only [map_add,map_pow,map_one,map_zero] using hh
  have hA := originAxisMultiplicity_of_externalWalsh i χ ψ j hj hK hL
    hAPN hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial ω hω htrace hone hordinary
  have hB := horizontalAxisMultiplicity_of_APN χ ψ j hj hL hAPN
    hχ0 hmul hcube hn hzero hadd hsquare hψnontrivial (i ω) hωL
  constructor <;> apply (eq_div_iff (by norm_num : (6 : ℂ)≠0)).mpr
  · linear_combination hA
  · linear_combination hB

end AxisTheorem
end ApnRigidity
