import ApnRigidity.Doubling
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace ApnRigidity

section Gold
variable {K : Type*} [Field K] [CharP K 2]

/-- Denominator-cleared translation in the final Gold sum of §84.5. -/
theorem gold_translate_cleared (y z : K) :
    (y+z)^3+z*(z+1)*(y+z) = y^3+z*(y^2+y+z) := by
  have h₂ : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  linear_combination (y^2*z+2*y*z^2+z^3)*h₂

theorem gold_translate_phase (y z : K) (hz : z ≠ 0) :
    (y+z)^3/z+(z+1)*(y+z)=y^3/z+(y^2+y+z) := by
  calc
    _ = ((y+z)^3+z*(z+1)*(y+z))/z := by
      field_simp [hz] <;> ring
    _ = (y^3+z*(y^2+y+z))/z := by rw [gold_translate_cleared]
    _ = _ := by field_simp [hz] <;> ring

/-- Translation cancels the linear term in the complete signed Gold sum.
The two assumptions are the additive-character law and vanishing of the
character on Artin–Schreier images. -/
theorem gold_sum_translation [Fintype K] (ψ : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (has : ∀ y, ψ (y^2+y)=1)
    (z : K) (hz : z ≠ 0) :
    (∑ y : K, ψ (y^3/z+(z+1)*y)) =
      ψ z * ∑ y : K, ψ (y^3/z) := by
  classical
  let e : K ≃ K :=
    { toFun := fun y => y+z
      invFun := fun y => y-z
      left_inv := fun y => add_sub_cancel_right y z
      right_inv := fun y => sub_add_cancel y z }
  calc
    (∑ y : K, ψ (y^3/z+(z+1)*y)) =
        ∑ y : K, ψ ((y+z)^3/z+(z+1)*(y+z)) := by
      exact (Equiv.sum_comp e (fun y : K => ψ (y^3/z+(z+1)*y))).symm
    _ = ∑ y : K, ψ z * ψ (y^3/z) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [gold_translate_phase y z hz, hadd, hadd, has, one_mul, mul_comm]
    _ = ψ z * ∑ y : K, ψ (y^3/z) := by
      rw [Finset.mul_sum]

end Gold
end ApnRigidity
