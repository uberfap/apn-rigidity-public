import ApnRigidity.MellinFamily
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open scoped BigOperators Classical

namespace ApnRigidity

section MellinExistence
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Pull back a primitive cyclic additive character along the
discrete logarithm of the unit group. Inverse rows are indexed by
negation. Orthogonality is the ordinary finite additive-character
orthogonality on ZMod n. -/
theorem mellinFamily_exists (n : ℕ) [NeZero n] (hcard : Nat.card Kˣ=n) :
    ∃ η ηi : ZMod n → K → ℂ, MellinFamily η ηi 0 := by
  classical
  let A : AddChar (ZMod n) ℂ := ZMod.stdAddChar
  have hA : A.IsPrimitive := ZMod.isPrimitive_stdAddChar n
  let e₀ : Kˣ ≃* Multiplicative (ZMod (Nat.card Kˣ)) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic Kˣ)).symm
  let e : Kˣ ≃* Multiplicative (ZMod n) := hcard ▸ e₀
  let l : K → ZMod n := fun x => if hx : x=0 then 0 else
    (e (Units.mk0 x hx)).toAdd
  let η : ZMod n → K → ℂ := fun r x =>
    if x=0 then 0 else A (r*l x)
  let ηi : ZMod n → K → ℂ := fun r x => η (-r) x
  have hl (x : K) (hx : x≠0) : l x=(e (Units.mk0 x hx)).toAdd := by
    unfold l
    rw [dif_neg hx]
  have hlmul (a b : K) (ha : a≠0) (hb : b≠0) :
      l (a*b)=l a+l b := by
    rw [hl _ (mul_ne_zero ha hb),hl a ha,hl b hb]
    have hu : Units.mk0 (a*b) (mul_ne_zero ha hb)=Units.mk0 a ha*Units.mk0 b hb := by
      apply Units.ext
      rfl
    rw [hu,map_mul]
    rfl
  have hleq (a b : K) (ha : a≠0) (hb : b≠0) :
      l a=l b ↔ a=b := by
    constructor
    · intro h
      rw [hl a ha,hl b hb] at h
      have hh := congrArg (fun z : ZMod n => Multiplicative.ofAdd z) h
      have he : e (Units.mk0 a ha)=e (Units.mk0 b hb) := hh
      have hu := e.injective he
      exact congrArg (fun u : Kˣ => (u : K)) hu
    · rintro rfl
      rfl
  have hη0 (r : ZMod n) : η r 0=0 := by simp [η]
  have hηv (r : ZMod n) (x : K) (hx : x≠0) :
      η r x=A (r*l x) := by simp [η,hx]
  have hηm (r : ZMod n) (a b : K) : η r (a*b)=η r a*η r b := by
    by_cases ha : a=0
    · simp [ha,hη0]
    · by_cases hb : b=0
      · simp [hb,hη0]
      · rw [hηv r _ (mul_ne_zero ha hb),hηv r a ha,hηv r b hb,
          hlmul a b ha hb,mul_add,A.map_add_eq_mul]
  have hpair (r : ZMod n) : IsInverseCharacterPair (η r) (ηi r) := by
    refine ⟨hη0 r,hη0 (-r),hηm r,hηm (-r),?_⟩
    intro x hx
    change η r x*η (-r) x=1
    rw [hηv r x hx,hηv (-r) x hx,← A.map_add_eq_mul]
    rw [show r*l x+(-r)*l x=0 by ring,A.map_zero_eq_one]
  have hn : n=Fintype.card K-1 := by
    rw [← hcard,Nat.card_eq_fintype_card,Fintype.card_units]
  have hnc : (Fintype.card (ZMod n) : ℂ)=(Fintype.card K : ℂ)-1 := by
    rw [ZMod.card,hn,Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)]
    norm_num
  have horth (a b : K) (ha : a≠0) (hb : b≠0) :
      (∑ r : ZMod n, η r a*ηi r b)=
        if a=b then (Fintype.card K : ℂ)-1 else 0 := by
    have hsum : (∑ r : ZMod n, η r a*ηi r b)=
        ∑ r : ZMod n, A (r*(l a-l b)) := by
      apply Finset.sum_congr rfl
      intro r _
      change η r a*η (-r) b=_
      rw [hηv r a ha,hηv (-r) b hb,← A.map_add_eq_mul]
      congr 1
      ring
    rw [hsum,AddChar.sum_mulShift (l a-l b) hA]
    have he : l a-l b=0 ↔ a=b := (sub_eq_zero).trans (hleq a b ha hb)
    by_cases h : a=b
    · rw [if_pos h,if_pos (he.mpr h),hnc]
    · rw [if_neg h,if_neg (fun hz => h (he.mp hz))]
      norm_num
  have htriv (a : K) (ha : a≠0) : η 0 a=1 := by
    rw [hηv 0 a ha,zero_mul,A.map_zero_eq_one]
  let c : Kˣ := e.symm (Multiplicative.ofAdd (1 : ZMod n))
  have hc : (c : K)≠0 := Units.ne_zero c
  have hlc : l (c : K)=1 := by
    rw [hl _ hc]
    have hu : Units.mk0 (c : K) hc=c := by
      apply Units.ext
      rfl
    rw [hu]
    change (e (e.symm (Multiplicative.ofAdd (1 : ZMod n)))).toAdd=1
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hsum (r : ZMod n) (hr : r≠0) : (∑ a : K, η r a)=0 := by
    apply multiplicative_sum_zero (η r) (hηm r) (c : K) hc
    rw [hηv r _ hc,hlc,mul_one]
    exact fun h => hr ((hA.zmod_char_eq_one_iff n r).mp h)
  refine ⟨η,ηi,⟨hpair,horth,htriv,?_,hsum,?_⟩⟩
  · intro a ha
    change η (-(0 : ZMod n)) a=1
    rw [neg_zero]
    exact htriv a ha
  · intro r hr
    change (∑ a : K, η (-r) a)=0
    exact hsum (-r) (neg_ne_zero.mpr hr)

end MellinExistence
end ApnRigidity
