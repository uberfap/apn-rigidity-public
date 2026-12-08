import ApnRigidity.TraceZeroDiscrepancy
import ApnRigidity.OrdinaryMaskFormula
import ApnRigidity.OutputThird

open scoped BigOperators Classical

namespace ApnRigidity

section WeightedOrdinary
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

noncomputable def normalizedOutputWalsh (ψ : L → ℂ) (j : ℕ) (a : L) : ℂ :=
  outputWalsh ψ (4^j) a / ((4 : ℂ)^j)^2

noncomputable def fixedKl (ψ : L → ℂ) (j : ℕ) (k : L) : ℂ :=
  ∑ x ∈ (fixedNonzero j : Finset L), ψ (x+k/x)

noncomputable def ordinaryMaskDomain (j : ℕ) : Finset L :=
  Finset.univ.filter (fun a : L => quinticT (4^j) a≠0 ∧ a≠1)

noncomputable def ordinaryCoordinateDomain (j : ℕ) : Finset L :=
  Finset.univ.filter (fun z : L => quinticT (4^j) z≠1 ∧ z≠0)

@[simp] theorem mem_ordinaryMaskDomain (j : ℕ) (a : L) :
    a ∈ ordinaryMaskDomain j ↔ quinticT (4^j) a≠0 ∧ a≠1 := by
  simp [ordinaryMaskDomain]

@[simp] theorem mem_ordinaryCoordinateDomain (j : ℕ) (z : L) :
    z ∈ ordinaryCoordinateDomain j ↔ quinticT (4^j) z≠1 ∧ z≠0 := by
  simp [ordinaryCoordinateDomain]

/-- Restrict the certified ordinary-mask bijection by deleting
exactly its exceptional pair (1,0). -/
theorem ordinaryMask_reindex (j : ℕ)
    (hL : Fintype.card L=(4^j)^5) (f : L → ℂ) :
    (∑ a ∈ (ordinaryMaskDomain j : Finset L), f (ordinaryMaskZ (4^j) a))=
      ∑ z ∈ (ordinaryCoordinateDomain j : Finset L), f z := by
  classical
  let e := ordinaryMaskEquiv (L:=L) j hL
  let oneA : {a : L // quinticT (4^j) a≠0} :=
    ⟨1,by rw [quinticT_one]; exact one_ne_zero⟩
  have heone : (e oneA).val=0 := ordinaryMask_one j hL
  apply Finset.sum_bij (fun a _ => ordinaryMaskZ (4^j) a)
  · intro a ha
    obtain ⟨ht,ha1⟩ := (mem_ordinaryMaskDomain j a).mp ha
    let x : {a : L // quinticT (4^j) a≠0} := ⟨a,ht⟩
    refine (mem_ordinaryCoordinateDomain j _).mpr ⟨(e x).property,?_⟩
    intro hz
    have hh : e x=e oneA := Subtype.ext (hz.trans heone.symm)
    have h := congrArg Subtype.val (e.injective hh)
    exact ha1 h
  · intro a ha b hb h
    let x : {a : L // quinticT (4^j) a≠0} :=
      ⟨a,((mem_ordinaryMaskDomain j a).mp ha).1⟩
    let y : {a : L // quinticT (4^j) a≠0} :=
      ⟨b,((mem_ordinaryMaskDomain j b).mp hb).1⟩
    have hh : e x=e y := Subtype.ext h
    exact congrArg Subtype.val (e.injective hh)
  · intro z hz
    obtain ⟨ht,hz0⟩ := (mem_ordinaryCoordinateDomain j z).mp hz
    let y : {z : L // quinticT (4^j) z≠1} := ⟨z,ht⟩
    let x := e.symm y
    have hx : e x=y := e.apply_symm_apply y
    refine ⟨x.val,(mem_ordinaryMaskDomain j _).mpr ⟨x.property,?_⟩,?_⟩
    · intro h
      have h' : x=oneA := Subtype.ext h
      rw [h'] at hx
      exact hz0 ((congrArg Subtype.val hx).symm.trans heone)
    · exact congrArg Subtype.val hx
  · intros
    rfl

/-- U_chi(H) with the actual extension character. The squared
restriction is its norm-lift source character. -/
noncomputable def ordinaryWeightedH (χ ψ : L → ℂ) (j : ℕ) : ℂ :=
  ∑ z ∈ (ordinaryCoordinateDomain j : Finset L),
    (χ (1+quinticT (4^j) z))^2*
      ψ (quinticE2 (4^j) z+(1+quinticT (4^j) z))*
      walshCubicDiscrepancy ((4 : ℂ)^j)
        (fixedKl ψ j (quinticN (4^j) z/(1+quinticT (4^j) z)))

/-- The original ordinary signed Walsh formula is an explicit
external premise. All coordinate changes and cubic twists are
derived, and the sum excludes the exceptional mask. -/
theorem ordinaryWeightedH_eq (χ ψ : L → ℂ) (j : ℕ)
    (hL : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hWalsh : ∀ a : L, quinticT (4^j) a≠0 → a≠1 →
      normalizedOutputWalsh ψ j a=
        ψ (quinticE2 (4^j) a/(quinticT (4^j) a)^2+
          quinticN (4^j) a/(quinticT (4^j) a)^3)*
        fixedKl ψ j (quinticN (4^j) ((quinticT (4^j) a)^2+
          quinticN (4^j) a/a)/(quinticT (4^j) a)^12)) :
    (∑ a ∈ (ordinaryMaskDomain j : Finset L),
      χ a*walshCubicDiscrepancy ((4 : ℂ)^j) (normalizedOutputWalsh ψ j a))=
      ordinaryWeightedH χ ψ j := by
  classical
  let f : L → ℂ := fun z =>
    (χ (1+quinticT (4^j) z))^2*
      ψ (quinticE2 (4^j) z+(1+quinticT (4^j) z))*
      walshCubicDiscrepancy ((4 : ℂ)^j)
        (fixedKl ψ j (quinticN (4^j) z/(1+quinticT (4^j) z)))
  change _=∑ z ∈ (ordinaryCoordinateDomain j : Finset L), f z
  rw [← ordinaryMask_reindex j hL f]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨ht,ha1⟩ := (mem_ordinaryMaskDomain j a).mp ha
  have he := ordinaryMask_transport_formula j a hL ht ψ (fixedKl ψ j)
    (normalizedOutputWalsh ψ j a) (hWalsh a ht ha1)
  have hc := ordinaryMask_character χ hmul hcube j a hL ht
  rw [quinticNorm_character χ hχ0 hmul hcube] at hc
  have hχ : (χ (ordinaryMaskU (4^j) a))^2=χ a := by
    rw [← hc,← pow_mul]
    exact character_four_eq χ hχ0 hmul hcube a
  let P := ψ (quinticE2 (4^j) (ordinaryMaskZ (4^j) a)+ordinaryMaskU (4^j) a)
  let W := fixedKl ψ j (quinticN (4^j) (ordinaryMaskZ (4^j) a)/
    ordinaryMaskU (4^j) a)
  have hP : P^2=1 := by dsimp [P]; rw [pow_two,← hadd,add_self_charTwo,hzero]
  change normalizedOutputWalsh ψ j a=P*W at he
  change χ a*walshCubicDiscrepancy ((4 : ℂ)^j) (normalizedOutputWalsh ψ j a)=
    (χ (ordinaryMaskU (4^j) a))^2*P*walshCubicDiscrepancy ((4 : ℂ)^j) W
  rw [he,hχ]
  unfold walshCubicDiscrepancy
  linear_combination χ a*P*W^3*hP

end WeightedOrdinary
end ApnRigidity
