import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Complex.Basic

open scoped BigOperators

namespace ApnRigidity

/-- The exponent in the Dobbertin family; the base parameter is s=4^j. -/
def dobbertinExponent (s : ℕ) : ℕ :=
  s^4+s^3+s^2+s-1

def dobbertin {L : Type*} [Field L] (s : ℕ) (x : L) : L :=
  x ^ dobbertinExponent s

/-- The actual original axis character sum. The map χL is to be
instantiated with a nontrivial cubic character of the extension field. -/
noncomputable def axisTrace {L : Type*} [Field L] [Fintype L]
    (s : ℕ) (χL : L → ℂ) : ℂ :=
  ∑ x : L, χL (1+dobbertin s x+dobbertin s (x+1))

/-- The zero-denominator convention used throughout the manuscript. -/
noncomputable def ratioChar {K : Type*} [Field K]
    (χ : K → ℂ) (a b : K) : ℂ := by
  classical
  exact if b=0 then 0 else χ (a/b)

noncomputable def kernelJ {K : Type*} [Field K] [Fintype K]
    (χ : K → ℂ) (k : K) : ℂ :=
  ∑ x : K, ratioChar χ (x*(x+1)) (x+k)

def pKernel {K : Type*} [Field K] (w : K) : K :=
  w/(1+w)^2

def phiKernel {K : Type*} [Field K] (w : K) : K :=
  w^3/(1+w)^2

/-- The complete base-field correlation of §83. The cubic conjugate
is represented as χ squared. Excluded terms are explicitly zero. -/
noncomputable def finalCorrelation {K : Type*} [Field K] [Fintype K]
    (χ ψ : K → ℂ) : ℂ := by
  classical
  exact ∑ w : K, ∑ d : K, ∑ u : K,
    if w=0 ∨ w=1 ∨ d=0 then 0 else
      χ w * (χ u)^2 * kernelJ χ (u+(u^2+u)/d) *
        ψ (pKernel w*u+phiKernel w*d)

def gaussSign (j : ℕ) : ℂ := -((-2 : ℂ)^j)

/-- A statement to be proved, not a theorem already established by Lean.
The finite-field cardinality and character laws must be supplied in
the future proof. -/
def correlationGoal {K : Type*} [Field K] [Fintype K]
    (j : ℕ) (χ ψ : K → ℂ) : Prop :=
  finalCorrelation χ ψ =
    (4 : ℂ)^(2*j)+4*(4 : ℂ)^j-4*(4 : ℂ)^j*gaussSign j

def axisTraceGoal {L : Type*} [Field L] [Fintype L]
    (j : ℕ) (χL : L → ℂ) : Prop :=
  axisTrace (4^j) χL = (4 : ℂ)^(2*j)*gaussSign j

end ApnRigidity
