import ApnRigidity.WalshMoments

open scoped BigOperators Classical

namespace ApnRigidity

section AxisMoment
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- Equality of the power-map and cube-map fibre cardinalities.
This is the arithmetic condition needed of the Dobbertin exponent,
not a premise about the Walsh or axis character sums. -/
noncomputable def dobbertinCubeFibres (s : ℕ) (L : Type*) [Field L] [CharP L 2] [Fintype L] : Prop :=
  ∀ y : L, (Finset.univ.filter (fun x : L => dobbertin s x=y)).card=(cubeRoots y).card

theorem dobbertin_power_sum (ψ : L → ℂ) (s : ℕ)
    (hfib : dobbertinCubeFibres s L) (a : L) :
    (∑ x : L, ψ (a*dobbertin s x))=goldW ψ a 0 := by
  classical
  calc
    _ = ∑ y : L, ∑ _x ∈ Finset.univ.filter (fun x : L => dobbertin s x=y), ψ (a*y) :=
      (Finset.sum_fiberwise' Finset.univ (dobbertin s) (fun y : L => ψ (a*y))).symm
    _ = ∑ y : L, ∑ _x ∈ cubeRoots y, ψ (a*y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_const,Finset.sum_const,hfib y]
    _ = ∑ x : L, ψ (a*x^3) := by
      change (∑ y : L, ∑ _x ∈ Finset.univ.filter (fun x : L => x^3=y), ψ (a*y))=_
      exact Finset.sum_fiberwise' Finset.univ (fun x : L => x^3) (fun y : L => ψ (a*y))
    _ = _ := by simp [goldW]

theorem axisDelta_zero_one (s : ℕ) (hF0 : dobbertin s (0 : L)=0) :
    axisDelta s (0 : L)=0 ∧ axisDelta s (1 : L)=0 := by
  have hF1 : dobbertin s (1 : L)=1 := by simp [dobbertin]
  constructor <;> simp [axisDelta,hF0,hF1,add_self_charTwo]

/-- Nonzero x permits the bijective normalization y=x*u. -/
theorem axisTriple_normalize (ψ : L → ℂ) (s : ℕ)
    (hzero : ψ 0=1) (hF0 : dobbertin s (0 : L)=0) :
    axisTriple ψ s=(Fintype.card L : ℂ)+
      ∑ u : L, ∑ x ∈ Finset.univ.filter (fun x : L => x ≠ 0),
        ψ (dobbertin s x*axisDelta s u) := by
  classical
  unfold axisTriple
  have h0 : (∑ y : L, ψ (dobbertin s 0+dobbertin s y+dobbertin s (0+y)))=
      (Fintype.card L : ℂ) := by
    simp [hF0,add_self_charTwo,hzero]
  have hpart := Finset.sum_erase_add (Finset.univ : Finset L)
    (fun x => ∑ y : L, ψ (dobbertin s x+dobbertin s y+dobbertin s (x+y)))
      (Finset.mem_univ (0 : L))
  dsimp only at hpart
  rw [h0] at hpart
  have hfilter : (Finset.univ : Finset L).erase 0=
      Finset.univ.filter (fun x : L => x ≠ 0) := by ext x; simp
  rw [hfilter] at hpart
  rw [← hpart]
  have he :
      (∑ x ∈ Finset.univ.filter (fun x : L => x ≠ 0),
        ∑ y : L, ψ (dobbertin s x+dobbertin s y+dobbertin s (x+y)))=
      ∑ x ∈ Finset.univ.filter (fun x : L => x ≠ 0),
        ∑ u : L, ψ (dobbertin s x*axisDelta s u) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    calc
      _ = ∑ u : L, ψ (dobbertin s x+dobbertin s (x*u)+dobbertin s (x+x*u)) :=
        (Equiv.sum_comp (scaleEquivGC x hx0)
          (fun y : L => ψ (dobbertin s x+dobbertin s y+dobbertin s (x+y)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [show x+x*u=x*(u+1) by ring,dobbertin_mul s x u,dobbertin_mul s x (u+1)]
        unfold axisDelta
        congr 1
        ring
  rw [he,Finset.sum_comm]
  ring

/-- The nonzero power sum distinguishes a zero delta exactly,
and otherwise uses the already derived scaled cubic Gauss sum. -/
theorem axisTriple_slice (χ ψ : L → ℂ) (s : ℕ)
    (hfib : dobbertinCubeFibres s L) (hF0 : dobbertin s (0 : L)=0)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : L, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω a : L) (hω : ω^2+ω+1=0) :
    (∑ x ∈ Finset.univ.filter (fun x : L => x ≠ 0), ψ (dobbertin s x*a))=
      (if a=0 then (Fintype.card L : ℂ) else 0)-1+
        gaussSumK χ ψ*(χ a+(χ a)^2) := by
  classical
  have hfilter : Finset.univ.filter (fun x : L => x ≠ 0)=
      (Finset.univ : Finset L).erase 0 := by ext x; simp
  rw [hfilter]
  have h := Finset.sum_erase_add (Finset.univ : Finset L)
    (fun x => ψ (dobbertin s x*a)) (Finset.mem_univ (0 : L))
  simp only [hF0,zero_mul,hzero] at h
  have he : (∑ x : L, ψ (dobbertin s x*a))=goldW ψ a 0 := by
    simpa only [mul_comm] using dobbertin_power_sum ψ s hfib a
  rw [he] at h
  by_cases ha : a=0
  · rw [ha] at h ⊢
    simp [goldW,hzero,hχ0] at h ⊢
    linear_combination h
  · rw [if_neg ha,zero_sub]
    rw [gold_zero_linear χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
      hψnontrivial ω a hω ha] at h
    linear_combination h

/-- The ordered triple sum in §10. The APN input is explicitly the
absence of any extra zero of the original axis delta. -/
theorem axisTriple_value (χ ψ : L → ℂ) (s : ℕ)
    (hfib : dobbertinCubeFibres s L) (hF0 : dobbertin s (0 : L)=0)
    (hAPN : ∀ u : L, axisDelta s u=0 → u=0 ∨ u=1)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : L, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : L) (hω : ω^2+ω+1=0) :
    axisTriple ψ s=2*(Fintype.card L : ℂ)+2*gaussSumK χ ψ*axisTrace s χ := by
  classical
  rw [axisTriple_normalize ψ s hzero hF0]
  simp_rw [axisTriple_slice χ ψ s hfib hF0 hχ0 hmul hcube hχnontrivial hzero hadd
    hsquare hψnontrivial ω _ hω]
  have h01 := axisDelta_zero_one s hF0
  have hzeroIff : ∀ u : L, axisDelta s u=0 ↔ u=0 ∨ u=1 := by
    intro u
    constructor
    · exact hAPN u
    · rintro (rfl | rfl)
      · exact h01.1
      · exact h01.2
  simp_rw [hzeroIff,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,axisTrace_square_character χ hmul s]
  have hsum : (∑ u : L, if u=0 ∨ u=1 then (Fintype.card L : ℂ) else 0)=
      2*(Fintype.card L : ℂ) := by
    have he : ∀ u : L, (if u=0 ∨ u=1 then (Fintype.card L : ℂ) else 0)=
        (if u=0 then (Fintype.card L : ℂ) else 0)+
        (if u=1 then (Fintype.card L : ℂ) else 0) := by
      intro u
      by_cases h0 : u=0
      · subst u; simp
      · by_cases h1 : u=1 <;> simp [h0,h1]
    simp_rw [he,Finset.sum_add_distrib]
    simp
    <;> ring
  rw [hsum]
  change _ = 2*(Fintype.card L : ℂ)+2*gaussSumK χ ψ*axisTrace s χ
  have ht : (∑ u : L, χ (axisDelta s u))=axisTrace s χ := rfl
  rw [ht]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]
  ring

/-- The original sixth-moment discrepancy of §80(5), before the
quintic Walsh distribution is invoked. -/
theorem axisWalsh_discrepancy (χ ψ : L → ℂ) (s : ℕ)
    (hfib : dobbertinCubeFibres s L) (hF0 : dobbertin s (0 : L)=0)
    (hAPN : ∀ u : L, axisDelta s u=0 → u=0 ∨ u=1)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : L, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (∑ v : L, ((axisWalsh ψ s v)^3-4*(Fintype.card L : ℂ)*axisWalsh ψ s v))=
      2*(Fintype.card L : ℂ)*gaussSumK χ ψ*
        (axisTrace s χ-gaussSumK χ ψ) := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    axisWalsh_first ψ s hzero hadd hψnontrivial hF0,
    axisWalsh_third ψ s hzero hadd hψnontrivial,
    axisTriple_value χ ψ s hfib hF0 hAPN hχ0 hmul hcube hχnontrivial hzero hadd
      hsquare hψnontrivial ω hω]
  have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial
  linear_combination 2*(Fintype.card L : ℂ)*hg

end AxisMoment
end ApnRigidity
