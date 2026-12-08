import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial doubling in characteristic two, as used in §85.
The hypotheses are algebraic equations, not assumptions about the desired
character-sum identity. The denominator-cleared form avoids division at
exceptional fibres. -/

namespace ApnRigidity

section Doubling

variable {K : Type*} [Field K] [CharP K 2]

private theorem two_zero : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

theorem square_add_charTwo (a b : K) : (a + b)^2 = a^2 + b^2 := by
  have h₂ : (2 : K) = 0 := two_zero
  linear_combination (a*b)*h₂

theorem add_self_charTwo (a : K) : a+a = 0 := by
  have h₂ : (2 : K) = 0 := two_zero
  linear_combination a*h₂

/-- The tangent-intersection cubic factors with a repeated root at w. -/
theorem doubling_factorization (γ w y m n q X : K)
    (hc : y^2 + γ*(w+1)*y = w^3)
    (hm : γ*(w+1)*m = w^2 + γ*y)
    (hn : n = y + m*w)
    (hq : q = m^2 + γ*m) :
    X^3 + (m*X+n)^2 + γ*(X+1)*(m*X+n) =
      (X+w)^2*(X+q) := by
  have h₂ : (2 : K) = 0 := two_zero
  have hlin : γ*(m+n) = w^2 := by
    linear_combination γ*hn + hm + (γ*y)*h₂
  have hline : m*w+n = y := by
    linear_combination hn + (m*w)*h₂
  have hval : w^3+(m*w+n)^2+γ*(w+1)*(m*w+n)=0 := by
    rw [hline]
    linear_combination hc + w^3*h₂
  have hconst : n^2+γ*n=w^2*q := by
    linear_combination hval - w*hlin + w^2*hq -
      (w^3+m*w*n+q*w^2)*h₂
  linear_combination -X^2*hq + X*hlin + hconst +
    (m*n*X-X*w*(X+q))*h₂

/-- The square of the rational duplication coordinate, cleared of denominators. -/
theorem doubling_coordinate (γ w y m q : K)
    (hc : y^2 + γ*(w+1)*y = w^3)
    (hm : γ*(w+1)*m = w^2 + γ*y)
    (hq : q = m^2 + γ*m) :
    q*(γ*(w+1))^2 = (w*(w+γ))^2 := by
  have h₂ : (2 : K) = 0 := two_zero
  linear_combination (γ*(w+1))^2*hq +
    (m*γ*(w+1)+w^2+γ*y+γ^2*(w+1))*hm +
    γ^2*hc + (γ*y*w^2+(γ^2-γ)*w^3)*h₂

/-- The product of the three line evaluations, counted with multiplicity. -/
theorem doubling_line_product (γ w y m n q : K)
    (hc : y^2 + γ*(w+1)*y = w^3)
    (hm : γ*(w+1)*m = w^2 + γ*y)
    (hn : n = y + m*w)
    (hq : q = m^2 + γ*m) :
    y^2*(m*q+n)=n^3 := by
  have h₂ : (2 : K) = 0 := two_zero
  have hlin : γ*(m+n) = w^2 := by
    linear_combination γ*hn + hm + (γ*y)*h₂
  have hline : m*w+n = y := by
    linear_combination hn + (m*w)*h₂
  have hconst : n^2+γ*n=w^2*q := by
    simpa using doubling_factorization γ w y m n q 0 hc hm hn hq
  have hp : (m*w+n)^2*(m*q+n)=n^3 := by
    linear_combination -m^3*hconst - m^2*n*hlin + m*n^2*hq +
      (m^3*n^2+γ*m^3*n+γ*m^2*n^2+m*w*n*(m*q+n))*h₂
  rwa [hline] at hp

/-- The coordinate equation is equivalent to the inverse quadratic. -/
theorem doubling_inverse_quadratic (γ w r q : K) (hr : r^2=q) :
    q*(γ*(w+1))^2=(w*(w+γ))^2 ↔
      w^2+γ*(1+r)*w+γ*r=0 := by
  have h₂ : (2 : K) = 0 := two_zero
  have he : w^2+γ*(1+r)*w+γ*r =
      w*(w+γ)+r*(γ*(w+1)) := by ring
  rw [he]
  constructor
  · intro h
    have hz : (w*(w+γ)+r*(γ*(w+1)))^2=0 := by
      rw [square_add_charTwo, mul_pow r (γ*(w+1)) 2, hr, ← h]
      exact add_self_charTwo _
    have hz' : (w*(w+γ)+r*(γ*(w+1))) *
        (w*(w+γ)+r*(γ*(w+1)))=0 := by
      simpa only [pow_two] using hz
    rcases mul_eq_zero.mp hz' with h0 | h0
    · exact h0
    · exact h0
  · intro h
    have hz : (w*(w+γ)+r*(γ*(w+1)))^2=0 := by rw [h]; simp
    rw [square_add_charTwo, mul_pow r (γ*(w+1)) 2, hr] at hz
    linear_combination -hz + (q*(γ*(w+1))^2)*h₂

/-- The third intersection, after replacing its second coordinate by
the conjugate root, lies on the same affine curve. -/
theorem doubling_image_curve (γ w y m n q Y : K)
    (hc : y^2+γ*(w+1)*y=w^3)
    (hm : γ*(w+1)*m=w^2+γ*y)
    (hn : n=y+m*w)
    (hq : q=m^2+γ*m)
    (hY : Y=m*q+n+γ*(q+1)) :
    Y^2+γ*(q+1)*Y=q^3 := by
  have h₂ : (2 : K) = 0 := two_zero
  have hp := doubling_factorization γ w y m n q q hc hm hn hq
  rw [add_self_charTwo q, mul_zero] at hp
  rw [hY]
  linear_combination hp +
    ((m*q+n)*γ*(q+1)+(γ*(q+1))^2-q^3)*h₂

/-- After clearing denominators the second coordinate is affine-linear in y.
For q different from one its coefficient is nonzero whenever γ is nonzero. -/
theorem doubling_second_coordinate (γ w y m n q Y : K)
    (hm : γ*(w+1)*m=w^2+γ*y)
    (hn : n=y+m*w)
    (hY : Y=m*q+n+γ*(q+1)) :
    γ*(w+1)*Y=w^2*(q+w)+γ*(q+1)*y+γ^2*(w+1)*(q+1) := by
  have h₂ : (2 : K) = 0 := two_zero
  linear_combination (γ*(w+1))*hY + (γ*(w+1))*hn +
    (q+w)*hm + (γ*w*y)*h₂

end Doubling
end ApnRigidity
