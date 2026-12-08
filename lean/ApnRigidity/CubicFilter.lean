import ApnRigidity.CompleteTransfer

open scoped BigOperators Classical

namespace ApnRigidity

section CubicFilter
variable {K : Type*} [Field K] [CharP K 2]

private theorem two_zero_cf : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

theorem cubic_sum_product (a b q : K) (hab : a*b=q) :
    (a+b)^3+q*(a+b)=a^3+b^3 := by
  have h₂ : (2 : K) = 0 := two_zero_cf
  linear_combination -(a+b)*hab + 2*a*b*(a+b)*h₂

theorem cubic_quadratic_power (t q a : K) (ha : a^2+t*a=q) :
    a^3=(t^2+q)*a+q*t := by
  have h₂ : (2 : K) = 0 := two_zero_cf
  linear_combination a*ha - t*ha - q*t*h₂

/-- A nonzero right-hand side excludes a zero inverse denominator. -/
theorem cubic_inverse_denominator (t q d : K)
    (hd : d ≠ 0) (ht : t^3+q*t=d) : t^2+q ≠ 0 := by
  intro h
  apply hd
  linear_combination -ht + t*h

/-- A cube root of one resolvent root produces a cubic root. -/
theorem cube_to_cubic (q d y a : K)
    (hy0 : y ≠ 0) (hy : y^2+d*y=q^3) (ha : a^3=y) :
    (a+q/a)^3+q*(a+q/a)=d := by
  have h₂ : (2 : K) = 0 := two_zero_cf
  have ha0 : a ≠ 0 := by
    intro he
    apply hy0
    simpa [he] using ha.symm
  let b := q/a
  have hab : a*b=q := by
    dsimp [b]
    field_simp [ha0] <;> ring
  have hp : y*b^3=q^3 := by
    rw [← ha, ← mul_pow,hab]
  have hp' : y*(y+d)=q^3 := by
    linear_combination hy
  have hb : b^3=y+d := by
    apply mul_left_cancel₀ hy0
    exact hp.trans hp'.symm
  change (a+b)^3+q*(a+b)=d
  rw [cubic_sum_product a b q hab,ha,hb,← add_assoc,add_self_charTwo,zero_add]

/-- Every cubic root lifts uniquely to a cube root of a fixed rational
resolvent root, by the explicit inverse (y+qt)/(t²+q). This avoids
any quadratic-extension arithmetic in the split case. -/
theorem cubic_to_cube (q d y t : K)
    (hd : d ≠ 0) (hy : y^2+d*y=q^3) (ht : t^3+q*t=d) :
    ∃ a : K, a^2+t*a=q ∧ a^3=y := by
  have h₂ : (2 : K) = 0 := two_zero_cf
  let e := t^2+q
  have he : e ≠ 0 := cubic_inverse_denominator t q d hd ht
  let a := (y+q*t)/e
  have hA : e*a=y+q*t := by
    dsimp [a]
    field_simp [he] <;> ring
  have htE : t*e=d := by
    dsimp [e]
    linear_combination ht
  have hsq : e^2*(a^2+t*a)=e^2*q := by
    calc
      _ = (e*a)^2+(t*e)*(e*a) := by ring
      _ = (y+q*t)^2+d*(y+q*t) := by rw [hA,htE]
      _ = _ := by
        rw [square_add_charTwo y (q*t)]
        dsimp [e]
        linear_combination hy - q*t*ht
  have haquad : a^2+t*a=q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    exact hsq
  have hcube := cubic_quadratic_power t q a haquad
  have ha3 : a^3=y := by
    change a^3=e*a+q*t at hcube
    rw [hA,add_assoc,add_self_charTwo,add_zero] at hcube
    exact hcube
  exact ⟨a,haquad,ha3⟩

/-- The two descriptions are bijective, not merely equinumerous
by an unproved splitting assertion. -/
theorem cubic_root_lift_unique (q d y t : K)
    (hd : d ≠ 0) (hy : y^2+d*y=q^3) (ht : t^3+q*t=d) :
    ∃! a : K, a^2+t*a=q ∧ a^3=y := by
  obtain ⟨a,ha,hac⟩ := cubic_to_cube q d y t hd hy ht
  refine ⟨a,⟨ha,hac⟩,?_⟩
  intro b hb
  have h₁ := cubic_quadratic_power t q a ha
  have h₂ := cubic_quadratic_power t q b hb.1
  rw [hac] at h₁
  rw [hb.2] at h₂
  apply mul_left_cancel₀ (cubic_inverse_denominator t q d hd ht)
  exact add_right_cancel (h₂.symm.trans h₁)

/-- Two distinct rational cubic roots force a rational root of the
quadratic resolvent. The only extra field input is a primitive third
root, expressed by its elementary quadratic equation. -/
theorem two_cubic_roots_force_resolvent (ω q d t u : K)
    (hω : ω^2+ω+1=0) (ht : t^3+q*t=d) (hu : u^3+q*u=d)
    (htu : t ≠ u) : ∃ y : K, y^2+d*y=q^3 := by
  have h₂ : (2 : K) = 0 := two_zero_cf
  have htu0 : t+u ≠ 0 := by
    intro h
    apply htu
    linear_combination h-u*h₂
  have hprod : (t+u)*(t^2+t*u+u^2+q)=0 := by
    linear_combination ht+hu+(d+t*u*(t+u))*h₂
  have hq0 := (mul_eq_zero.mp hprod).resolve_left htu0
  have hq : t^2+t*u+u^2=q := by
    linear_combination hq0-q*h₂
  let a := u+ω*t
  let b := a+t
  have hab : a*b=q := by
    dsimp [a,b]
    linear_combination hq+t^2*hω+(u*ω*t-t^2)*h₂
  have ht' : a+b=t := by
    dsimp [b]
    linear_combination a*h₂
  have hc := cubic_sum_product a b q hab
  rw [ht',ht] at hc
  refine ⟨a^3,?_⟩
  have hp : a^3*b^3=q^3 := by rw [← mul_pow,hab]
  rw [hc]
  linear_combination hp+a^6*h₂

end CubicFilter
end ApnRigidity
