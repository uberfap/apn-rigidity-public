import ApnRigidity.AxisInputs
import ApnRigidity.KernelMellin

open scoped BigOperators Classical

namespace ApnRigidity

section WalshMask
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- Walsh sum with input mask one and variable output mask. -/
noncomputable def outputWalsh (ψ : L → ℂ) (s : ℕ) (a : L) : ℂ :=
  ∑ x : L, ψ (x+a*dobbertin s x)

/-- Every nonzero input mask is transported by homogeneity to
the inverse-power output mask. -/
theorem axisWalsh_to_output (ψ : L → ℂ) (s : ℕ) (v : L) (hv : v≠0) :
    axisWalsh ψ s v=outputWalsh ψ s (dobbertin s (1/v)) := by
  classical
  have hi : 1/v ≠ 0 := div_ne_zero one_ne_zero hv
  unfold axisWalsh outputWalsh
  calc
    _ = ∑ x : L, ψ (v*((1/v)*x)+dobbertin s ((1/v)*x)) :=
      (Equiv.sum_comp (scaleEquivGC (1/v) hi)
        (fun x : L => ψ (v*x+dobbertin s x))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [dobbertin_mul]
      congr 1
      field_simp [hv] <;> ring

theorem outputWalsh_zero (ψ : L → ℂ) (s : ℕ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) :
    outputWalsh ψ s 0=0 := by
  unfold outputWalsh
  simpa only [zero_mul,add_zero,one_mul] using
    additive_sum_zero_scaled ψ hadd hnontrivial 1 one_ne_zero

/-- A weighted sum along the Dobbertin map is the cubic-character
root filter, for any complex-valued test function. -/
theorem dobbertin_sum_character_filter (χ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (ω : L) (hω : ω^2+ω+1=0) (f : L → ℂ) :
    (∑ x : L, f (dobbertin (4^j) x))=
      ∑ a : L, (1+χ a+(χ a)^2)*f a := by
  classical
  calc
    _ = ∑ a : L, ∑ _x ∈ Finset.univ.filter
        (fun x : L => dobbertin (4^j) x=a), f a :=
      (Finset.sum_fiberwise' Finset.univ (dobbertin (4^j)) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_const,nsmul_eq_mul,dobbertin_cube_fibre_card j hj hcard a]
      change ((cubeRoots a).card : ℂ)*f a=_
      rw [cube_root_character_count χ hχ0 hmul hcube hnontrivial ω a hω]

/-- Inverting the nonzero input masks has no effect on a power-map
test sum. The zero term is explicitly removed from both sides. -/
theorem inverse_dobbertin_sum_filter (χ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (ω : L) (hω : ω^2+ω+1=0) (f : L → ℂ) (hf : f 0=0) :
    (∑ v ∈ Finset.univ.filter (fun v : L => v≠0),
      f (dobbertin (4^j) (1/v)))=
      ∑ a : L, (1+χ a+(χ a)^2)*f a := by
  classical
  have he := Equiv.sum_comp (reciprocalEquiv (1 : L) one_ne_zero)
    (fun x => f (dobbertin (4^j) x))
  change (∑ v : L, f (dobbertin (4^j) (1/v)))=
    ∑ v : L, f (dobbertin (4^j) v) at he
  rw [nonzero_sum_complete (fun v : L => f (dobbertin (4^j) (1/v)))]
  simp only [div_zero,dobbertin_zero_of_parameter,hf,sub_zero]
  rw [he,dobbertin_sum_character_filter χ j hj hcard hχ0 hmul hcube
    hnontrivial ω hω]

noncomputable def walshCubicDiscrepancy (Q W : ℂ) : ℂ := W^3-4*Q*W

/-- The excluded input mask zero contributes no discrepancy,
since its Walsh value is twice the actual extension Gauss sum. -/
theorem axisWalsh_zero_discrepancy (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    walshCubicDiscrepancy (Fintype.card L : ℂ) (axisWalsh ψ (4^j) 0)=0 := by
  have he : axisWalsh ψ (4^j) 0=2*gaussSumK χ ψ := by
    unfold axisWalsh
    simp only [zero_mul,zero_add]
    have h := dobbertin_power_sum ψ (4^j) (dobbertinCubeFibres_of_card j hj hcard) 1
    simp only [one_mul] at h
    rw [h,gold_zero_linear χ ψ hχ0 hmul hcube hnontrivial hzero hadd hsquare
      hψnontrivial ω 1 hω one_ne_zero,cubic_character_one χ hcube]
    ring
  rw [he]
  unfold walshCubicDiscrepancy
  have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hnontrivial hzero hadd
    hsquare hψnontrivial
  linear_combination 8*gaussSumK χ ψ*hg

/-- Exact cube-mask reduction of the original discrepancy. No
external signed Walsh formula is used in this reindexing. -/
theorem axisWalsh_discrepancy_mask_filter (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (∑ v : L, walshCubicDiscrepancy (Fintype.card L : ℂ) (axisWalsh ψ (4^j) v))=
      ∑ a : L, (1+χ a+(χ a)^2)*
        walshCubicDiscrepancy (Fintype.card L : ℂ) (outputWalsh ψ (4^j) a) := by
  classical
  let f : L → ℂ := fun a =>
    walshCubicDiscrepancy (Fintype.card L : ℂ) (outputWalsh ψ (4^j) a)
  have hf : f 0=0 := by simp [f,outputWalsh_zero ψ _ hadd hψnontrivial,
    walshCubicDiscrepancy]
  have hzeroSlice := axisWalsh_zero_discrepancy χ ψ j hj hcard hχ0 hmul hcube
    hnontrivial hzero hadd hsquare hψnontrivial ω hω
  have hnonzero :
      (∑ v ∈ Finset.univ.filter (fun v : L => v≠0),
        walshCubicDiscrepancy (Fintype.card L : ℂ) (axisWalsh ψ (4^j) v))=
      ∑ v ∈ Finset.univ.filter (fun v : L => v≠0),
        f (dobbertin (4^j) (1/v)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [axisWalsh_to_output ψ _ v (Finset.mem_filter.mp hv).2]
  rw [nonzero_sum_complete (fun v : L =>
    walshCubicDiscrepancy (Fintype.card L : ℂ) (axisWalsh ψ (4^j) v)),
    hzeroSlice,sub_zero] at hnonzero
  rw [hnonzero,inverse_dobbertin_sum_filter χ j hj hcard hχ0 hmul hcube
    hnontrivial ω hω f hf]

end WalshMask
end ApnRigidity
