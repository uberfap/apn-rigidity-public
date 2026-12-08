import ApnRigidity.SplitDensity
import ApnRigidity.MomentConvolution

open scoped BigOperators Classical

namespace ApnRigidity

section SplitCorrection
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- The corrected density is exactly the density used in §§82–83.
It is defined wholly over K, with no reference to a cubic field. -/
noncomputable def correctedSplitDensity (χ : K → ℂ) (r : K) : ℂ :=
  if r=0 then 0 else if r=1 then 1 else
    (Fintype.card K : ℂ)+1+kernelJ χ (1/(1+r))

theorem splitTraceMoment_density (η : K → ℂ) (hη0 : η 0=0) :
    splitTraceMoment η=
      ∑ r ∈ (nonzeroK : Finset K), η r*splitTraceDensity r := by
  classical
  unfold splitTraceMoment
  unfold splitTraceDensity
  have he :
      (∑ r : K, η r*∑ x ∈ (nonzeroK : Finset K), ∑ y ∈ (nonzeroK : Finset K),
          if splitTraceProduct x y=r then (1 : ℂ) else 0)=
        ∑ x ∈ (nonzeroK : Finset K), ∑ y ∈ (nonzeroK : Finset K),
          η (splitTraceProduct x y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have hterm : ∀ r : K, η r*(if splitTraceProduct x y=r then (1 : ℂ) else 0)=
        if r=splitTraceProduct x y then η (splitTraceProduct x y) else 0 := by
      intro r
      by_cases h : r=splitTraceProduct x y
      · subst r
        simp
      · simp [h,Ne.symm h]
    simp_rw [hterm]
    simp
  unfold nonzeroK at *
  rw [nonzero_sum_complete (fun r : K => η r*∑ x ∈ Finset.univ.filter (fun x : K => x≠0), ∑ y ∈ Finset.univ.filter (fun y : K => y≠0), if splitTraceProduct x y=r then (1 : ℂ) else 0)]
  rw [he]
  simp [hη0]

theorem correctedSplitDensity_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0) (r : K) (hr : r≠0) :
    correctedSplitDensity χ r=
      splitTraceDensity r+6-(if r=1 then 3*(Fintype.card K : ℂ) else 0) := by
  unfold correctedSplitDensity
  rw [if_neg hr]
  by_cases hr1 : r=1
  · subst r
    rw [if_pos rfl,if_pos rfl,splitTraceDensity_one]
    ring
  · rw [if_neg hr1,if_neg hr1,
      splitTraceDensity_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω r hr hr1]
    ring

/-- On every nontrivial Mellin frequency the corrected base-field
density gives exactly the original multiplier b_eta. The constant
six is annihilated by character orthogonality; the correction
3s at r=1 changes the -4s of the split multiplier to -s. -/
theorem mellinMultiplier_correctedSplit (χ ψ η ηi : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : K) (hω : ω^2+ω+1=0)
    (hη : IsInverseCharacterPair η ηi)
    (hsum : (∑ x : K, η x)=0) (hsumi : (∑ x : K, ηi x)=0) :
    mellinMultiplier ψ ηi=
      (∑ r ∈ (nonzeroK : Finset K), η r*correctedSplitDensity χ r)-
        (Fintype.card K : ℂ) := by
  classical
  rw [mellinMultiplier_split η ηi ψ hη hzero hadd hψn hsum hsumi,
    splitTraceMoment_density η hη.1]
  let S : Finset K := nonzeroK
  have he : (∑ r ∈ S, η r*correctedSplitDensity χ r)=
      ∑ r ∈ S, ((η r*splitTraceDensity r+6*η r)-
        (if r=1 then 3*(Fintype.card K : ℂ) else 0)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [correctedSplitDensity_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω hω
      r (Finset.mem_filter.mp hr).2]
    by_cases hr1 : r=1
    · subst r
      rw [if_pos rfl,inverseCharacter_one η ηi hη]
      ring
    · rw [if_neg hr1]
      ring
  rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have hs : (∑ r ∈ S, η r)=0 := by
    unfold S nonzeroK
    rw [nonzero_sum_complete,hsum,hη.1,sub_zero]
  have h1 : (1 : K)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_ne_zero⟩
  rw [hs]
  simp [h1]
  ring

/-- Algebraic fourth-moment assembly with the direct split density.
Here M is the trivial fourth-moment row, F is the all-frequency
Mellin inverse, and P is the already derived joint Jacobi sum.
The trivial extension b'_1=(s-1)(s-7) is the one appropriate to
the uncorrected split density, rather than the cubic-field density. -/
theorem fourthMoment_split_assembly (s g V M F P : ℂ)
    (hg : g^2=s) (hM : M=g-s) (hF : F=1-g) (hP : P=2*g-s-1)
    (hV : V=g*((s-5)*F+P)-(s-7)*M) :
    V= -g*(s-1) := by
  rw [hM,hF,hP] at hV
  linear_combination hV+(7-s)*hg

/-- The corrected density is interchangeable with the split
density at all nontrivial frequencies. Once the sixth inverse
Mellin formula is proved, this scalar identity restores exactly
the normalization of §83. -/
theorem splitDensity_sixth_assembly (s g V M E J : ℂ)
    (hs : s≠0)
    (hV : V=(s-5)*M+2*g*E+(g/s)*J-4*g*E-(s-7)*M) :
    V=2*M-2*g*E+(g/s)*J := by
  linear_combination hV

end SplitCorrection
end ApnRigidity

