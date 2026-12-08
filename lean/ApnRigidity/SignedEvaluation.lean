import ApnRigidity.SignedGoldBridge

open scoped BigOperators Classical

namespace ApnRigidity

section SignedEvaluation
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def signedGoldA (χ ψ : K → ℂ) : ℂ :=
  ∑ v : K, ∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
    signedVWeight χ v*ψ (a+1)*goldW ψ (1/(a*v)) (a+1)

theorem punctured_translate_sum (f : K → ℂ) :
    (∑ b ∈ Finset.univ.filter (fun b : K => b ≠ 0 ∧ b ≠ 1), f (b+1))=
      ∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1), f a := by
  classical
  apply Finset.sum_bij (fun b _ => b+1)
  · intro b hb
    obtain ⟨hb0,hb1⟩ := (Finset.mem_filter.mp hb).2
    have h : b+1 ≠ 1 := by
      intro he
      apply hb0
      exact add_right_cancel (he.trans (zero_add (1 : K)).symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,add_one_ne_zero_charTwo hb1,h⟩
  · intro b hb b' hb' he
    exact add_right_cancel he
  · intro a ha
    obtain ⟨ha0,ha1⟩ := (Finset.mem_filter.mp ha).2
    have h : a+1 ≠ 1 := by
      intro he
      apply ha0
      exact add_right_cancel (he.trans (zero_add (1 : K)).symm)
    refine ⟨a+1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,add_one_ne_zero_charTwo ha1,h⟩,?_⟩
    rw [add_assoc,add_self_charTwo,add_zero]
  · intros
    rfl

theorem nonzero_sum_boundary (f : K → ℂ) :
    (∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0), f a)=
      (∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1), f a)+f 1 := by
  classical
  let S : Finset K := Finset.univ.filter (fun a : K => a ≠ 0)
  have he : S.erase 1=Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1) := by
    ext a
    simp [S,and_comm]
  have h1 : (1 : K) ∈ S := by simp [S]
  have h := Finset.sum_erase_add S f h1
  rw [he] at h
  exact h.symm

/-- Completing b+1 to the nonzero field adds exactly the a=1 slice. -/
theorem signedGold_boundary (χ ψ : K → ℂ) (hzero : ψ 0=1) :
    signedGoldA χ ψ=signedGoldSum χ ψ+
      ∑ v : K, signedVWeight χ v*goldW ψ (1/v) 0 := by
  classical
  unfold signedGoldA signedGoldSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  let f : K → ℂ := fun a => signedVWeight χ v*ψ (a+1)*goldW ψ (1/(a*v)) (a+1)
  change (∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0), f a)=_
  rw [nonzero_sum_boundary f]
  have hf : (∑ b ∈ Finset.univ.filter (fun b : K => b ≠ 0 ∧ b ≠ 1),
      signedVWeight χ v*ψ b*goldW ψ (signedGoldC b v) b)=
      ∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1), f a := by
    rw [← punctured_translate_sum f]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [f,signedGoldC]
    rw [add_assoc b 1 1,add_self_charTwo,add_zero]
  rw [hf]
  dsimp [f]
  rw [add_self_charTwo,one_mul,hzero,mul_one]

/-- At the added boundary the product reduces to a ratio character
and a translated square character. -/
theorem signed_boundary_weight (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (v : K) (hv : v ≠ 0) :
    signedVWeight χ v*(χ (1/v)+(χ (1/v))^2)=
      χ (v/(1+v))+(χ (v+1))^2 := by
  have hχ1 : χ 1=1 := cubic_character_one χ hcube
  have h3 := character_value_cube χ hmul hcube v hv
  unfold signedVWeight
  rw [cubic_character_div χ hχ0 hmul hcube 1 v,hχ1,one_mul,
    cubic_character_div χ hχ0 hmul hcube v (1+v),hmul v (v+1),add_comm 1 v]
  have h4 : (χ v)^4=χ v := by linear_combination χ v*h3
  have h6 : (χ v)^6=1 := by linear_combination ((χ v)^3+1)*h3
  calc
    _ = (χ v)^6*(χ (v+1))^2+(χ v)^4*(χ (v+1))^2 := by ring
    _ = _ := by rw [h6,h4]; ring

/-- The extra a=1 slice is exactly -2G. -/
theorem signed_boundary_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ v : K, signedVWeight χ v*goldW ψ (1/v) 0)= -2*gaussSumK χ ψ := by
  classical
  let G := gaussSumK χ ψ
  have hχ1 := cubic_character_one χ hcube
  have he : (∑ v : K, signedVWeight χ v*goldW ψ (1/v) 0)=
      ∑ v : K, G*(χ (v/(1+v))+(χ (v+1))^2-(if v=0 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v=0
    · simp [hv,signedVWeight,hχ0,hχ1]
    · rw [if_neg hv,sub_zero,gold_zero_linear χ ψ hχ0 hmul hcube hχnontrivial
        hzero hadd hsquare hψnontrivial ω (1/v) hω (div_ne_zero one_ne_zero hv)]
      calc
        _ = G*(signedVWeight χ v*(χ (1/v)+(χ (1/v))^2)) := by dsimp [G]; ring
        _ = _ := by rw [signed_boundary_weight χ hχ0 hmul hcube v hv]
  rw [he,← Finset.mul_sum]
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have htrans : (∑ v : K, (χ (v+1))^2)=0 :=
    (Equiv.sum_comp (translationEquivOC 1) (fun v : K => (χ v)^2)).trans
      (cubic_character_square_sum_zero χ hmul hcube c hc hn)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ratio_character_sum χ hχ0 hmul hcube ⟨c,hc,hn⟩,htrans]
  simp
  <;> dsimp [G]
  <;> ring

/-- Expanding the Gold sum and using psi(1)=1 gives the exact raw
triple sum of equation (13), with no missing a=1 or v=1 terms. -/
theorem signedGoldA_eq_raw (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (ω : K) (hω : ω^2+ω+1=0) :
    signedGoldA χ ψ=completedVRaw χ ψ := by
  classical
  unfold signedGoldA
  have he :
      (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0),
        ∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
          signedVWeight χ v*ψ (a+1)*goldW ψ (1/(a*v)) (a+1))=
      ∑ v : K, ∑ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
        signedVWeight χ v*ψ (a+1)*goldW ψ (1/(a*v)) (a+1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v _ hv
    have hv0 : v=0 := by simpa using hv
    simp [hv0,signedVWeight,hχ0]
  rw [← he]
  unfold completedVRaw
  apply Finset.sum_congr rfl
  intro v _
  unfold goldW
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  have h1 : ψ 1=1 := additive_character_one ψ hzero hadd hsquare ω hω
  have hphase : a+1+(1/(a*v)*x^3+(a+1)*x)=
      (x+a*(x+1)+x^3/(a*v))+1 := by ring
  unfold signedVWeight
  calc
    _ = (χ (v*(v+1)))^2*ψ (a+1+(1/(a*v)*x^3+(a+1)*x)) := by rw [hadd (a+1) (1/(a*v)*x^3+(a+1)*x),mul_assoc]
    _ = _ := by rw [hphase,hadd,h1,mul_one]

/-- Full signed correlation (14), stated using the original triple sum. -/
theorem signedU_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    signedU χ ψ=gaussSumK χ ψ-2*(Fintype.card K : ℂ) := by
  have h₁ := signedU_phase_sum χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hψnontrivial
  have h₂ := signedPhase_gold_sum χ ψ hχ0 hmul hcube hχnontrivial hadd hsquare
    hψnontrivial ω hω
  have h₃ := signedGold_boundary χ ψ hzero
  rw [signed_boundary_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω hω] at h₃
  have h₄ := signedGoldA_eq_raw χ ψ hχ0 hzero hadd hsquare ω hω
  have h₅ := completedVRaw_eq χ ψ hχ0 hadd
  have h₆ := completedV_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω hω
  linear_combination h₁+h₂-h₃+h₄+h₅+h₆

/-- The full completed polynomial correlation has the explicit value
of D in section 84.6. No correlation identity is taken as a hypothesis. -/
theorem completed_correlation_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    gaussSumK χ ψ+(∑ r : K, completedF χ r*polynomialP χ r)=
      (Fintype.card K : ℂ)*gaussSumK χ ψ+
        4*gaussSumK χ ψ-4*(Fintype.card K : ℂ) := by
  rw [completed_correlation_assembly χ ψ hχ0 hmul hcube hχnontrivial hzero hadd
    hsquare hψnontrivial ω hω,
    ordinaryU_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω,
    signedU_value χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial ω hω]
  ring

end SignedEvaluation
end ApnRigidity
