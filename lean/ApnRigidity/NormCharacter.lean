import ApnRigidity.CorrelationExpansion
import ApnRigidity.TraceZeroExact
import ApnRigidity.GoldMoment

open scoped BigOperators Classical

namespace ApnRigidity

section NormCharacter
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

theorem cubic_character_nat_power (χ : L → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (x : L) (n : ℕ) :
    χ (x^n)=(χ x)^n := by
  induction n with
  | zero => simp [cubic_character_one χ hcube]
  | succ n ih => rw [pow_succ,hmul,ih,pow_succ]

theorem cubic_character_fourPower (χ : L → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (j : ℕ) (x : L) :
    χ (x^(4^j))=χ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul,cubic_character_nat_power χ hmul hcube,ih,
      character_four_eq χ hχ0 hmul hcube]

/-- The extension character is squared by the quintic relative norm.
Consequently its squared restriction is exactly the norm-lift character. -/
theorem quinticNorm_character (χ : L → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (j : ℕ) (a : L) :
    χ (quinticN (4^j) a)=(χ a)^2 := by
  have hf : ∀ n : ℕ, χ (a^((4^j)^n))=χ a := by
    intro n
    rw [← pow_mul,cubic_character_fourPower χ hχ0 hmul hcube]
  unfold quinticN
  rw [hmul,hmul,hmul,hmul,cubic_character_fourPower χ hχ0 hmul hcube,
    hf 2,hf 3,hf 4]
  have h4 := character_four_eq χ hχ0 hmul hcube a
  linear_combination χ a*h4

theorem quinticNorm_character_cube_iff (χ : L → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (j : ℕ) (a : L) :
    χ (quinticN (4^j) a)=1 ↔ χ a=1 := by
  rw [quinticNorm_character χ hχ0 hmul hcube]
  constructor
  · intro h
    have h4 := character_four_eq χ hχ0 hmul hcube a
    linear_combination -h4+((χ a)^2+1)*h
  · intro h
    rw [h,one_pow]

theorem quintic_character_restriction_nontrivial {K : Type*} [Field K]
    [CharP K 2] [Fintype K] (i : K →+* L)
    (χ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1) :
    ∃ b : K, b≠0 ∧ χ (i b)≠1 := by
  classical
  obtain ⟨a,ha,hna⟩ := hn
  have hmem : quinticN (4^j) a ∈ (quinticFixedDomain j : Finset L) :=
    (mem_quinticFixedDomain j _).mpr (quinticN_fixed j a hL)
  rw [quinticFixedDomain_image i j hj hK] at hmem
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hmem
  refine ⟨b,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hb
    exact quinticN_ne_zero _ a ha hb.symm
  · rw [hb]
    exact fun h => hna ((quinticNorm_character_cube_iff χ hχ0 hmul hcube j a).mp h)

/-- The squared character first moment on the actual trace-zero
domain is the previously derived norm-weighted first moment. -/
theorem traceZeroWalsh_square_twist {K : Type*} [Field K] [CharP K 2] [Fintype K]
    (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ a ∈ (traceZeroNonzero j : Finset L),
      (χ a)^2*traceZeroWalsh ψ j a)=(((4 : ℂ)^j)^2-1)*gaussSign j := by
  have he := traceZeroWalsh_cubic_first i χ ψ j hj hK hL hχ0 hmul hcube
    (quintic_character_restriction_nontrivial i χ j hj hK hL hχ0 hmul hcube hn)
    hzero hadd hsquare hψnontrivial ω hω
  simp_rw [quinticNorm_character χ hχ0 hmul hcube] at he
  exact he

theorem traceZeroWalsh_actual_twist {K : Type*} [Field K] [CharP K 2] [Fintype K]
    (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ a : L, a≠0 ∧ χ a≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ a ∈ (traceZeroNonzero j : Finset L),
      χ a*traceZeroWalsh ψ j a)=(((4 : ℂ)^j)^2-1)*gaussSign j := by
  let χ' : L → ℂ := fun a => (χ a)^2
  have hz : χ' 0=0 := by simp [χ',hχ0]
  have hm : ∀ a b, χ' (a*b)=χ' a*χ' b := by
    intro a b
    dsimp [χ']
    rw [hmul,mul_pow]
  have hc : ∀ a, a≠0 → χ' (a^3)=1 := by
    intro a ha
    simp [χ',hcube a ha]
  have hn' : ∃ a : L, a≠0 ∧ χ' a≠1 := by
    obtain ⟨a,ha,hna⟩ := hn
    refine ⟨a,ha,?_⟩
    intro h
    have h4 := character_four_eq χ hχ0 hmul hcube a
    change (χ a)^2=1 at h
    apply hna
    linear_combination -h4+((χ a)^2+1)*h
  have he := traceZeroWalsh_square_twist i χ' ψ j hj hK hL hz hm hc hn'
    hzero hadd hsquare hψnontrivial ω hω
  change (∑ a ∈ (traceZeroNonzero j : Finset L),
    ((χ a)^2)^2*traceZeroWalsh ψ j a)=_ at he
  have h4 : ∀ a : L, ((χ a)^2)^2=χ a := by
    intro a
    rw [← pow_mul]
    exact character_four_eq χ hχ0 hmul hcube a
  simp_rw [h4] at he
  exact he

end NormCharacter
end ApnRigidity
