import ApnRigidity.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators Classical

namespace ApnRigidity

section CompleteTransfer

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

def tangentSlope (γ : K) (p : K × K) : K :=
  (p.1^2+γ*p.2)/(γ*(p.1+1))

def tangentIntercept (γ : K) (p : K × K) : K :=
  p.2+tangentSlope γ p*p.1

def imageFirst (γ : K) (p : K × K) : K :=
  (tangentSlope γ p)^2+γ*tangentSlope γ p

def imageSecond (γ : K) (p : K × K) : K :=
  tangentSlope γ p*imageFirst γ p+tangentIntercept γ p+γ*(imageFirst γ p+1)

def doublingMap (γ : K) (p : K × K) : K × K :=
  (imageFirst γ p,imageSecond γ p)

def sourceCondition (γ : K) (p : K × K) : Prop :=
  p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ≠ γ ∧
  p.2^2+γ*(p.1+1)*p.2=p.1^3

def targetCondition (γ : K) (p : K × K) : Prop :=
  p.1 ≠ 0 ∧ p.2^2+γ*(p.1+1)*p.2=p.1^3

noncomputable def doublingSource (γ : K) : Finset (K × K) :=
  Finset.univ.filter (sourceCondition γ)

noncomputable def doublingTarget (γ : K) : Finset (K × K) :=
  Finset.univ.filter (targetCondition γ)

@[simp] theorem mem_doublingSource (γ : K) (p : K × K) :
    p ∈ doublingSource γ ↔ sourceCondition γ p := by
  simp [doublingSource]

@[simp] theorem mem_doublingTarget (γ : K) (p : K × K) :
    p ∈ doublingTarget γ ↔ targetCondition γ p := by
  simp [doublingTarget]

theorem tangentSlope_equation (γ : K) (p : K × K)
    (hγ : γ ≠ 0) (hw : p.1 ≠ 1) :
    γ*(p.1+1)*tangentSlope γ p=p.1^2+γ*p.2 := by
  have hd := mul_ne_zero hγ (add_one_ne_zero_charTwo hw)
  unfold tangentSlope
  field_simp [hd,hγ,add_one_ne_zero_charTwo hw] <;> ring

/-- On the allowed source the map satisfies the exact polynomial relation. -/
theorem doublingMap_relation (γ : K) (p : K × K)
    (hγ : γ ≠ 0) (hp : sourceCondition γ p) :
    doublingRelation γ (doublingMap γ p).1 (doublingMap γ p).2 p := by
  rcases hp with ⟨_,hw1,_,hc⟩
  exact ⟨tangentSlope γ p,tangentIntercept γ p,hc,
    tangentSlope_equation γ p hγ hw1,rfl,rfl,rfl⟩

/-- Every image of an allowed source point has nonzero first coordinate
and satisfies the target curve equation. -/
theorem doublingMap_target (γ : K) (p : K × K)
    (hγ : γ ≠ 0) (hp : sourceCondition γ p) :
    targetCondition γ (doublingMap γ p) := by
  rcases hp with ⟨hw,hw1,hwγ,hc⟩
  have h₂ : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hplus : p.1+γ ≠ 0 := by
    intro h
    apply hwγ
    linear_combination h - γ*h₂
  have hm := tangentSlope_equation γ p hγ hw1
  have hcoord := doubling_coordinate γ p.1 p.2 (tangentSlope γ p)
    (imageFirst γ p) hc hm rfl
  change imageFirst γ p ≠ 0 ∧
    (imageSecond γ p)^2+γ*(imageFirst γ p+1)*imageSecond γ p=(imageFirst γ p)^3
  constructor
  · intro h
    have hz : (p.1*(p.1+γ))^2=0 := by simpa [h] using hcoord.symm
    exact (pow_ne_zero 2 (mul_ne_zero hw hplus)) hz
  · exact doubling_image_curve γ p.1 p.2 (tangentSlope γ p)
      (tangentIntercept γ p) (imageFirst γ p) (imageSecond γ p)
      hc hm rfl rfl rfl

/-- A rational inverse relation over a nonzero image point is precisely
an allowed source point mapping to that image. -/
theorem doublingRelation_iff_source_map (γ : K) (p t : K × K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (ht : t.1 ≠ 0) :
    doublingRelation γ t.1 t.2 p ↔
      sourceCondition γ p ∧ doublingMap γ p=t := by
  constructor
  · rintro ⟨m,n,hc,hm,hn,hq,hY⟩
    have hcoord := doubling_coordinate γ p.1 p.2 m t.1 hc hm hq
    obtain ⟨hw,hw1,hwγ⟩ := inverse_coordinate_exclusions γ p.1 t.1 hγ hγ1 ht hcoord
    have hd := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
    have hm' : tangentSlope γ p=m := by
      unfold tangentSlope
      apply (div_eq_iff hd).mpr
      rw [mul_comm m]
      exact hm.symm
    have hn' : tangentIntercept γ p=n := by
      unfold tangentIntercept
      rw [hm',hn]
    have hq' : imageFirst γ p=t.1 := by
      unfold imageFirst
      rw [hm',hq]
    have hY' : imageSecond γ p=t.2 := by
      unfold imageSecond
      rw [hm',hq',hn',hY]
    exact ⟨⟨hw,hw1,hwγ,hc⟩,Prod.ext hq' hY'⟩
  · rintro ⟨hp,he⟩
    have h := doublingMap_relation γ p hγ hp
    rw [he] at h
    exact h

theorem doubling_fibre_filter (γ : K) (t : K × K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (ht : t.1 ≠ 0) :
    (doublingSource γ).filter (fun p => doublingMap γ p=t) =
      doublingFibre γ t.1 t.2 := by
  ext p
  simp only [Finset.mem_filter,mem_doublingSource,mem_doublingFibre]
  exact (doublingRelation_iff_source_map γ p t hγ hγ1 ht).symm

/-- Squaring is surjective in any finite field of characteristic two,
by injectivity and finiteness. -/
theorem square_surjective_charTwo : Function.Surjective (fun x : K => x^2) :=
  Finite.surjective_of_injective (fun _ _ h => eq_of_square_eq_charTwo h)

/-- The single multiplicity theorem on the whole target, with the
exceptional image point included. -/
theorem doubling_fibre_multiplicity (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (γ : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (t : K × K)
    (ht : targetCondition γ t) :
    ((doublingFibre γ t.1 t.2).card : ℂ)=1+ψ (t.1/γ^2) := by
  rcases t with ⟨q,Y⟩
  rcases ht with ⟨hq0,hY⟩
  by_cases hq : q=1
  · subst q
    have hY' := exceptional_image_coordinate γ Y hY
    subst Y
    obtain ⟨w,hw⟩ := square_surjective_charTwo γ
    exact exceptional_fibre_multiplicity ψ hzero hadd hsquare hnontrivial γ w hγ hγ1 hw
  · obtain ⟨r,hr⟩ := square_surjective_charTwo q
    exact ordinary_fibre_multiplicity ψ hzero hadd hsquare hnontrivial γ q Y r hγ hq hr hY

def sourceWeight (χ : K → ℂ) (γ : K) (p : K × K) : ℂ :=
  (χ (p.2*(p.1*(p.1+γ)/(γ*(p.1+1)))))^2

def imageWeight (χ : K → ℂ) (p : K × K) : ℂ :=
  χ (p.1*p.2)

theorem doublingMap_weight (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (γ : K) (hγ : γ ≠ 0) (p : K × K)
    (hp : sourceCondition γ p) :
    sourceWeight χ γ p=imageWeight χ (doublingMap γ p) := by
  rcases hp with ⟨hw,hw1,hwγ,hc⟩
  exact (doubling_character_transfer χ hmul hcube γ p.1 p.2
    (tangentSlope γ p) (tangentIntercept γ p)
    (imageFirst γ p) (imageSecond γ p) hγ hw hw1 hwγ hc
    (tangentSlope_equation γ p hγ hw1) rfl rfl rfl).symm

/-- The complete weighted polynomial doubling transfer, including
the exceptional image q=1. The source and target are actual finite
sets of rational pairs; the multiplicities are proved rather than
supplied as hypotheses. This is the curve-coordinate form of §84(6). -/
theorem complete_doubling_transfer (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (γ : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    (∑ p ∈ doublingSource γ, sourceWeight χ γ p) =
      ∑ t ∈ doublingTarget γ, (1+ψ (t.1/γ^2))*imageWeight χ t := by
  classical
  have hmap : ∀ p ∈ doublingSource γ, doublingMap γ p ∈ doublingTarget γ := by
    intro p hp
    exact (mem_doublingTarget _ _).mpr
      (doublingMap_target γ p hγ ((mem_doublingSource _ _).mp hp))
  calc
    _ = ∑ p ∈ doublingSource γ, imageWeight χ (doublingMap γ p) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doublingMap_weight χ hmul hcube γ hγ p ((mem_doublingSource _ _).mp hp)
    _ = ∑ t ∈ doublingTarget γ, ∑ p ∈ (doublingSource γ).filter
          (fun p => doublingMap γ p=t), imageWeight χ t :=
      (Finset.sum_fiberwise_of_maps_to' hmap (imageWeight χ)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      have htc := (mem_doublingTarget _ _).mp ht
      rw [doubling_fibre_filter γ t hγ hγ1 htc.1, Finset.sum_const,
        nsmul_eq_mul, doubling_fibre_multiplicity ψ hzero hadd hsquare hnontrivial γ hγ hγ1 t htc]

end CompleteTransfer
end ApnRigidity
