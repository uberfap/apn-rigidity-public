import ApnRigidity.Doubling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace ApnRigidity

section Fibres
variable {K : Type*} [Field K] [CharP K 2]

private theorem two_eq_zero : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

theorem eq_of_square_eq_charTwo {a b : K} (h : a^2=b^2) : a=b := by
  have hz : (a+b)^2=0 := by
    rw [square_add_charTwo, h, add_self_charTwo]
  have hz' : (a+b)*(a+b)=0 := by simpa only [pow_two] using hz
  have hab : a+b=0 := (mul_eq_zero.mp hz').elim id id
  linear_combination hab - b*(two_eq_zero (K:=K))

theorem add_one_ne_zero_charTwo {a : K} (ha : a ≠ 1) : a+1 ≠ 0 := by
  intro h
  apply ha
  linear_combination h - (two_eq_zero (K:=K))

/-- The two geometric roots of a separable quadratic differ by its
linear coefficient. This describes the entire rational fibre if a root
is rational. -/
theorem quadratic_root_iff (b c a x : K) (ha : a^2+b*a=c) :
    x^2+b*x=c ↔ x=a ∨ x=a+b := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  constructor
  · intro hx
    have hprod : (x+a)*(x+a+b)=0 := by
      linear_combination hx + ha + (x*a+c)*h₂
    rcases mul_eq_zero.mp hprod with h | h
    · left
      linear_combination h - a*h₂
    · right
      linear_combination h - (a+b)*h₂
  · rintro (rfl | rfl)
    · exact ha
    · linear_combination ha + (a*b+b^2)*h₂

noncomputable def quadraticRoots [Fintype K] (b c : K) : Finset K := by
  classical
  exact Finset.univ.filter (fun x => x^2+b*x=c)

@[simp] theorem mem_quadraticRoots [Fintype K] (b c x : K) :
    x ∈ quadraticRoots b c ↔ x^2+b*x=c := by
  classical
  simp [quadraticRoots]

theorem quadraticRoots_eq_pair [Fintype K] (b c a : K)
    (ha : a^2+b*a=c) :
    quadraticRoots b c = ({a,a+b} : Finset K) := by
  classical
  ext x
  simp only [mem_quadraticRoots, Finset.mem_insert, Finset.mem_singleton]
  exact quadratic_root_iff b c a x ha

/-- Exact rational root count, including the empty fibre. -/
theorem quadraticRoots_card [Fintype K] (b c : K) (hb : b ≠ 0) :
    (quadraticRoots b c).card = if ∃ a : K, a^2+b*a=c then 2 else 0 := by
  classical
  by_cases h : ∃ a : K, a^2+b*a=c
  · obtain ⟨a,ha⟩ := h
    have hab : a ≠ a+b := by
      intro he
      apply hb
      linear_combination -he
    rw [if_pos ⟨a,ha⟩, quadraticRoots_eq_pair b c a ha]
    have hn : a ∉ ({a+b} : Finset K) := by simpa using hab
    rw [Finset.card_insert_of_notMem hn, Finset.card_singleton]
  · rw [if_neg h]
    have hempty : quadraticRoots b c = ∅ := by
      ext x
      simp only [mem_quadraticRoots, Finset.notMem_empty, iff_false]
      exact fun hx => h ⟨x,hx⟩
    rw [hempty, Finset.card_empty]

/-- Scaling reduces the splitting test to an Artin–Schreier equation. -/
theorem quadratic_as_iff (b c : K) (hb : b ≠ 0) :
    (∃ x : K, x^2+b*x=c) ↔ ∃ z : K, z^2+z=c/b^2 := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/b,?_⟩
    field_simp [hb]
    linear_combination hx
  · rintro ⟨z,hz⟩
    refine ⟨b*z,?_⟩
    have h := (eq_div_iff (pow_ne_zero 2 hb)).mp hz
    linear_combination h

/-- Root count under the usual Artin–Schreier splitting predicate.
The predicate is deliberately explicit: its identification with the
absolute trace is a separate finite-field theorem. -/
theorem quadraticRoots_card_of_as [Fintype K] (split : K → Prop)
    (hs : ∀ t, split t ↔ ∃ z : K, z^2+z=t)
    [DecidablePred split] (b c : K) (hb : b ≠ 0) :
    (quadraticRoots b c).card = if split (c/b^2) then 2 else 0 := by
  classical
  have he : (∃ x : K, x^2+b*x=c) ↔ split (c/b^2) :=
    (quadratic_as_iff b c hb).trans (hs _).symm
  by_cases h : split (c/b^2)
  · rw [quadraticRoots_card b c hb, if_pos (he.mpr h), if_pos h]
  · have hn : ¬ ∃ x : K, x^2+b*x=c := fun hx => h (he.mp hx)
    rw [quadraticRoots_card b c hb, if_neg hn, if_neg h]

/-- Clearing the inverse-coordinate equation gives a quartic identity
which is particularly useful in reconstructing the second coordinate. -/
theorem inverse_coordinate_polynomial (γ w q : K)
    (hc : q*(γ*(w+1))^2=(w*(w+γ))^2) :
    w^4+γ^2*(q+1)*w^2=γ^2*q := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  linear_combination -hc + (q*γ^2*w^2-γ*w^3+q*γ^2*w)*h₂

/-- The ordinary inverse formula for the tangent slope is forced to
satisfy the quadratic defining q. -/
theorem inverse_slope_equation (γ w q Y m : K)
    (hγ : γ ≠ 0) (hq : q ≠ 1)
    (hc : q*(γ*(w+1))^2=(w*(w+γ))^2)
    (hY : Y^2+γ*(q+1)*Y=q^3)
    (hm : γ*(q+1)*m=γ*Y+w^2+γ^2*(q+1)) :
    m^2+γ*m=q := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  have hp := inverse_coordinate_polynomial γ w q hc
  have hs : (γ*(q+1))^2*(m^2+γ*m)=(γ*(q+1))^2*q := by
    calc
      _ = (γ*(q+1)*m)^2+γ*(γ*(q+1))*(γ*(q+1)*m) := by ring
      _ = (γ*Y+w^2+γ^2*(q+1))^2+
          γ*(γ*(q+1))*(γ*Y+w^2+γ^2*(q+1)) := by rw [hm]
      _ = _ := by
        rw [square_add_charTwo (γ*Y+w^2) (γ^2*(q+1)),
          square_add_charTwo (γ*Y) (w^2)]
        linear_combination γ^2*hY + hp + (γ^4*(q+1)^2-γ^2*q^2)*h₂
  have hd : (γ*(q+1))^2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hγ (add_one_ne_zero_charTwo hq))
  have hz : (γ*(q+1))^2*(m^2+γ*m-q)=0 := by
    linear_combination hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)

/-- Reconstruct the original curve equation from the inverse slope. -/
theorem inverse_source_equation (γ w q m y : K)
    (hγ : γ ≠ 0)
    (hc : q*(γ*(w+1))^2=(w*(w+γ))^2)
    (hm : m^2+γ*m=q)
    (hy : γ*y=γ*(w+1)*m+w^2) :
    y^2+γ*(w+1)*y=w^3 := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  have hs : γ^2*(y^2+γ*(w+1)*y)=γ^2*w^3 := by
    calc
      _ = (γ*y)^2+γ*(γ*(w+1))*(γ*y) := by ring
      _ = (γ*(w+1)*m+w^2)^2+
          γ*(γ*(w+1))*(γ*(w+1)*m+w^2) := by rw [hy]
      _ = _ := by
        rw [square_add_charTwo (γ*(w+1)*m) (w^2)]
        linear_combination (γ*(w+1))^2*hm + hc +
          (w^4+γ*w^3+γ^2*w^2)*h₂
  have hz : γ^2*(y^2+γ*(w+1)*y-w^3)=0 := by
    linear_combination hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hγ))

/-- A rational inverse first coordinate lifts to exactly one rational
second coordinate over an ordinary image point. No group law or
algebraic closure is used in this existence and uniqueness proof. -/
theorem ordinary_inverse_fibre (γ w q Y : K)
    (hγ : γ ≠ 0) (hq : q ≠ 1)
    (hc : q*(γ*(w+1))^2=(w*(w+γ))^2)
    (hY : Y^2+γ*(q+1)*Y=q^3) :
    ∃! y : K, ∃ m n : K,
      y^2+γ*(w+1)*y=w^3 ∧
      γ*(w+1)*m=w^2+γ*y ∧
      n=y+m*w ∧ q=m^2+γ*m ∧
      Y=m*q+n+γ*(q+1) := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  have hq1 := add_one_ne_zero_charTwo hq
  have hd := mul_ne_zero hγ hq1
  let m := (γ*Y+w^2+γ^2*(q+1))/(γ*(q+1))
  let y := (γ*(w+1)*m+w^2)/γ
  let n := y+m*w
  have hm : γ*(q+1)*m=γ*Y+w^2+γ^2*(q+1) := by
    dsimp [m]
    field_simp [hd,hγ,hq1] <;> ring
  have hy : γ*y=γ*(w+1)*m+w^2 := by
    dsimp [y]
    field_simp [hγ] <;> ring
  have hmq := inverse_slope_equation γ w q Y m hγ hq hc hY hm
  have hcurve := inverse_source_equation γ w q m y hγ hc hmq hy
  have htangent : γ*(w+1)*m=w^2+γ*y := by
    linear_combination -hy - w^2*h₂
  have hYscaled : γ*(Y-(m*q+n+γ*(q+1)))=0 := by
    dsimp [n]
    linear_combination -hm -hy - (γ*m*w+w^2+γ^2*(q+1))*h₂
  have himage : Y=m*q+n+γ*(q+1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hYscaled).resolve_left hγ)
  refine ⟨y,⟨m,n,hcurve,htangent,rfl,hmq.symm,himage⟩,?_⟩
  intro y' hy'
  obtain ⟨m',n',_,ht',hn',_,hY'⟩ := hy'
  have hf := doubling_second_coordinate γ w y m n q Y htangent rfl himage
  have hf' := doubling_second_coordinate γ w y' m' n' q Y ht' hn' hY'
  have hz : (γ*(q+1))*(y'-y)=0 := by
    linear_combination hf - hf'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)

/-- At the exceptional image q=1 the inverse quadratic collapses
to the unique square root of γ. -/
theorem exceptional_inverse_coordinate (γ w : K) :
    (γ*(w+1))^2=(w*(w+γ))^2 ↔ w^2=γ := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  have he := doubling_inverse_quadratic γ w 1 1 (by simp)
  simp only [one_mul, one_pow, add_self_charTwo, zero_mul, add_zero] at he
  rw [he]
  constructor
  · intro h
    linear_combination h - γ*h₂
  · intro h
    linear_combination h + γ*h₂

/-- The image curve has exactly one second coordinate at q=1. -/
theorem exceptional_image_coordinate (γ Y : K)
    (h : Y^2+γ*(1+1)*Y=(1 : K)^3) : Y=1 := by
  apply eq_of_square_eq_charTwo
  simpa only [add_self_charTwo, mul_zero, zero_mul, add_zero, one_pow] using h

/-- The excluded source coordinates cannot occur above a nonzero
image coordinate on a nonsingular parameter. -/
theorem inverse_coordinate_exclusions (γ w q : K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hq : q ≠ 0)
    (hc : q*(γ*(w+1))^2=(w*(w+γ))^2) :
    w ≠ 0 ∧ w ≠ 1 ∧ w ≠ γ := by
  have h₂ : (2 : K) = 0 := two_eq_zero
  have hγp : γ+1 ≠ 0 := add_one_ne_zero_charTwo hγ1
  constructor
  · intro h
    subst w
    have hz : q*γ^2=0 := by simpa using hc
    exact (mul_ne_zero hq (pow_ne_zero 2 hγ)) hz
  constructor
  · intro h
    subst w
    have hz : (1+γ)^2=0 := by
      simpa only [add_self_charTwo, mul_zero, zero_pow (by decide : 2 ≠ 0),
        one_mul, zero_mul] using hc.symm
    exact (pow_ne_zero 2 (by simpa only [add_comm] using hγp)) hz
  · intro h
    subst w
    have hz : q*(γ*(γ+1))^2=0 := by
      simpa only [add_self_charTwo, mul_zero, zero_pow (by decide : 2 ≠ 0)] using hc
    exact (mul_ne_zero hq (pow_ne_zero 2 (mul_ne_zero hγ hγp))) hz

/-- At q=1, every rational second coordinate on the source curve at the
unique inverse first coordinate lifts, and its image is (1,1). -/
theorem exceptional_inverse_fibre (γ w y : K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    (∃ m n : K,
      y^2+γ*(w+1)*y=w^3 ∧
      γ*(w+1)*m=w^2+γ*y ∧
      n=y+m*w ∧ (1 : K)=m^2+γ*m ∧
      (1 : K)=m+n+γ*(1+1)) ↔
      w^2=γ ∧ y^2+γ*(w+1)*y=w^3 := by
  constructor
  · rintro ⟨m,n,hc,hm,_,hq,_⟩
    have h := doubling_coordinate γ w y m 1 hc hm hq
    exact ⟨(exceptional_inverse_coordinate γ w).mp (by simpa using h),hc⟩
  · rintro ⟨hw,hc⟩
    have hcoord := (exceptional_inverse_coordinate γ w).mpr hw
    have hw1 : w ≠ 1 := by
      intro h
      subst w
      exact hγ1 (by simpa using hw.symm)
    have hδ : γ*(w+1) ≠ 0 := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
    let m := (w^2+γ*y)/(γ*(w+1))
    let n := y+m*w
    have hm : γ*(w+1)*m=w^2+γ*y := by
      dsimp [m]
      field_simp [hδ,hγ,add_one_ne_zero_charTwo hw1] <;> ring
    have hf := doubling_coordinate γ w y m (m^2+γ*m) hc hm rfl
    have hz : (γ*(w+1))^2*(m^2+γ*m-1)=0 := by
      linear_combination hf - hcoord
    have hq : m^2+γ*m=1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hδ))
    have hY := doubling_image_curve γ w y m n 1
      (m*1+n+γ*(1+1)) hc hm rfl hq.symm rfl
    have hY' := exceptional_image_coordinate γ _ hY
    refine ⟨m,n,hc,hm,rfl,hq.symm,?_⟩
    simpa only [mul_one] using hY'.symm

end Fibres
end ApnRigidity
