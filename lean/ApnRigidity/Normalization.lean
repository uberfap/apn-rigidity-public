import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ApnRigidity

/-! The scalar identities closing §84. These lemmas do not assert that
the character sums satisfy their required evaluations. -/

/-- Arithmetic assembly of the two completed sums and the two boundary terms. -/
theorem correlation_value_of_completions
    (s g C D U₀ U₁ : ℂ)
    (hg : g^2=s) (hC : C=g*D) (hD : D=3*g+U₀+U₁)
    (h₀ : U₀=s*(g-2)) (h₁ : U₁=g-2*s) :
    C=s^2+4*s-4*s*g := by
  rw [hC,hD,h₀,h₁]
  linear_combination (s+4)*hg

/-- The exact final implication from the verified correlation and the
discrepancy identity. The latter must be proved separately. -/
theorem axis_trace_of_correlation (s g S C : ℂ)
    (hdisc : S-s^2*g=g*(C-s^2-4*s+4*s*g))
    (hC : C=s^2+4*s-4*s*g) :
    S=s^2*g := by
  linear_combination hdisc + g*hC

/-- Origin-axis normalization, assuming the actual counting identities. -/
theorem origin_axis_of_trace (Q h S A B : ℂ)
    (htotal : 2*(A+2*B)=Q-2)
    (hS : S=2*(A-B)) (htrace : S=h) :
    6*A=Q-2+2*h := by
  linear_combination htotal - 2*hS + 2*htrace

end ApnRigidity
