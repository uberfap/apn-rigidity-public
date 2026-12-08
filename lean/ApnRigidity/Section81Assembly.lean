import ApnRigidity.OrdinaryFirst
import ApnRigidity.MellinDistribution

open scoped BigOperators Classical

namespace ApnRigidity

section Section81Assembly
variable {K Z I : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype Z] [Fintype I]

/-- The nontrivial multiplier in section 81, defined directly
by the actual Kloosterman Mellin transform. -/
noncomputable def mellinMultiplier (ψ ηi : K → ℂ) : ℂ :=
  mellinTransform ηi (fun k => (ordinaryKl ψ k)^3-
    4*(Fintype.card K : ℂ)*ordinaryKl ψ k)/(gaussSumK ηi ψ)^2

noncomputable def mellinResidual (ψ ε ν : K → ℂ)
    (η ηi : I → K → ℂ) (e : I) : ℂ :=
  (∑ r ∈ (Finset.univ : Finset I).erase e,
    mellinMultiplier ψ (ηi r)*offDiagonalMoment ψ ε (η r) (ηi r) ν)/
    ((Fintype.card K : ℂ)-1)

/-- Combine the genuine distribution identity with the evaluated
trivial Kloosterman moment, leaving only the nontrivial multiplier. -/
theorem normTraceWeighted_H_residual (ψ ε ν : K → ℂ) (T N E : Z → K)
    (η ηi : I → K → ℂ) (e : I)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ r, IsInverseCharacterPair (η r) (ηi r))
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ r : I, η r a*ηi r b)=if a=b then (Fintype.card K : ℂ)-1 else 0)
    (htriv : ∀ x : K, x≠0 → η e x=1)
    (htrivi : ∀ x : K, x≠0 → ηi e x=1)
    (hsum : ∀ r, r≠e → (∑ x : K, η r x)=0)
    (hsumi : ∀ r, r≠e → (∑ x : K, ηi r x)=0)
    (hν0 : ν 0=0) (hνsum : (∑ x : K, ν x)=0)
    (htrace : ∀ r d, coefficientTrace ψ ε (η r) T N E d=
      eulerPower 5 (refinementA ψ ε (η r) d) (refinementB ψ ε (η r) d))
    (ω : K) (hω : ω^2+ω+1=0) :
    normTraceWeighted ψ ν
      (fun k => (ordinaryKl ψ k)^3-4*(Fintype.card K : ℂ)*ordinaryKl ψ k) T N E=
      ((Fintype.card K : ℂ)-1)*normTraceWeighted ψ ν (fun _ => 1) T N E+
      (Fintype.card K : ℂ)^2*mellinResidual ψ ε ν η ηi e := by
  classical
  let s : ℂ := Fintype.card K
  let H : K → ℂ := fun k => (ordinaryKl ψ k)^3-4*s*ordinaryKl ψ k
  let D : I → ℂ := fun r => offDiagonalMoment ψ ε (η r) (ηi r) ν
  let B : I → ℂ := fun r => mellinMultiplier ψ (ηi r)
  have he := normTraceWeighted_distribution ψ ε ν H T N E η ηi e hε hη
    hzero hadd hsquare hn horth htriv htrivi hsum hsumi hν0 hνsum htrace
  have hH : (∑ k ∈ Finset.univ.filter (fun k : K => k≠0), H k)=(s-1)^2 :=
    ordinaryKl_discrepancy_nonzero_sum ψ hzero hadd hn ω hω
  rw [hH] at he
  have hnon :
      (∑ r ∈ (Finset.univ : Finset I).erase e,
        mellinTransform (ηi r) H*(gaussSumK (η r) ψ)^2*D r)=
      s^2*(∑ r ∈ (Finset.univ : Finset I).erase e,B r*D r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hr0 := (Finset.mem_erase.mp hr).1
    have hg := inverseCharacter_gauss_product (η r) (ηi r) ψ (hη r)
      hzero hadd hn (hsum r hr0)
    have hs0 : s≠0 := by
      dsimp [s]
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
    have hgi : gaussSumK (ηi r) ψ≠0 := by
      intro hz
      rw [hz,mul_zero] at hg
      exact hs0 hg.symm
    change mellinTransform (ηi r) H*(gaussSumK (η r) ψ)^2*D r=
      s^2*((mellinTransform (ηi r) H/(gaussSumK (ηi r) ψ)^2)*D r)
    have hg' : (gaussSumK (η r) ψ)^2*(gaussSumK (ηi r) ψ)^2=s^2 := by
      rw [← mul_pow,hg]
    field_simp [hgi]
    linear_combination mellinTransform (ηi r) H*D r*hg'
  rw [hnon] at he
  have hs : s-1≠0 := by
    intro h
    have hh : s=1 := sub_eq_zero.mp h
    dsimp [s] at hh
    have hc : Fintype.card K=1 := by exact_mod_cast hh
    have hlt : 1<Fintype.card K := Fintype.one_lt_card
    omega
  change normTraceWeighted ψ ν H T N E=
    (s-1)*normTraceWeighted ψ ν (fun _ => 1) T N E+
      s^2*((∑ r ∈ (Finset.univ : Finset I).erase e,B r*D r)/(s-1))
  apply mul_left_cancel₀ hs
  field_simp [hs]
  linear_combination he

/-- The unweighted off-diagonal sum is fixed by the first
Kloosterman moment; only the correlation with b_eta is unknown. -/
theorem normTraceWeighted_Kl_unweighted (ψ ε ν : K → ℂ) (T N E : Z → K)
    (η ηi : I → K → ℂ) (e : I)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ r, IsInverseCharacterPair (η r) (ηi r))
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ r : I, η r a*ηi r b)=if a=b then (Fintype.card K : ℂ)-1 else 0)
    (htriv : ∀ x : K, x≠0 → η e x=1)
    (htrivi : ∀ x : K, x≠0 → ηi e x=1)
    (hsum : ∀ r, r≠e → (∑ x : K, η r x)=0)
    (hsumi : ∀ r, r≠e → (∑ x : K, ηi r x)=0)
    (hν0 : ν 0=0) (hνsum : (∑ x : K, ν x)=0)
    (htrace : ∀ r d, coefficientTrace ψ ε (η r) T N E d=
      eulerPower 5 (refinementA ψ ε (η r) d) (refinementB ψ ε (η r) d)) :
    ((Fintype.card K : ℂ)-1)*normTraceWeighted ψ ν (ordinaryKl ψ) T N E=
      normTraceWeighted ψ ν (fun _ => 1) T N E+
      (Fintype.card K : ℂ)^2*(∑ r ∈ (Finset.univ : Finset I).erase e,
        offDiagonalMoment ψ ε (η r) (ηi r) ν) := by
  classical
  rw [normTraceWeighted_distribution ψ ε ν (ordinaryKl ψ) T N E η ηi e hε hη
    hzero hadd hsquare hn horth htriv htrivi hsum hsumi hν0 hνsum htrace,
    ordinaryKl_nonzero_sum ψ hzero hadd hn,one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 := (Finset.mem_erase.mp hr).1
  rw [mellin_ordinaryKl (ηi r) ψ (hη r).2.1 (hη r).2.2.2.1 hadd,
    ← mul_pow, mul_comm (gaussSumK (ηi r) ψ),
    inverseCharacter_gauss_product (η r) (ηi r) ψ (hη r) hzero hadd hn (hsum r hr0)]

/-- Scalar assembly of the exact §81 discrepancy. Keeping this
lemma separate makes the normalizing factors independently visible. -/
theorem section81_residual_equiv (s g U R : ℂ) (hs : s≠0)
    (hU : U=(s-1)*(s^2*g-1)+s^2*R) :
    U=(s+1)*(s-1)^2+s^4+s^3*g ↔ R=s^2+s-1+g := by
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linear_combination h-hU
  · intro h
    linear_combination hU+s^2*h

theorem section81_unweighted_value (s g D : ℂ) (hs : s≠0)
    (h : (s-1)*(s+1-s^2*g)=(s^2*g-1)+s^2*D) :
    D=1-s*g := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  linear_combination -h

/-- The two remaining moment evaluations, if supplied separately,
combine with the exact residual target without any extra identity. -/
theorem section82_residual_equiv (s g V1 V2 : ℂ)
    (h1 : V1= -g*(s-1)) :
    V2-5*V1=s^2+s-1+g ↔ V2=s^2+s-1+(6-5*s)*g := by
  constructor
  · intro h
    linear_combination h+5*h1
  · intro h
    linear_combination h-5*h1

end Section81Assembly
end ApnRigidity
