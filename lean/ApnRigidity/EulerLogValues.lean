import ApnRigidity.EulerRecurrence

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section EulerLogValues
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- The finite weighted recurrence becomes the logarithmic
derivative of the actual degree-two Euler polynomial. -/
theorem euler_log_recurrence (ψ ε η : K → ℂ) (d : K)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b)
    (N n : ℕ) (hn : n≤N)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    (n : ℂ)*eulerDegreeSum ψ ε η d n=
      ∑ m ∈ Finset.range (n+1),
        monicLogCoeff (eulerPolynomialWeight ψ ε η d) N m*
          eulerDegreeSum ψ ε η d (n-m) := by
  have he := monic_weight_recurrence (eulerPolynomialWeight ψ ε η d)
    (eulerPolynomialWeight_mul ψ ε η hε hη hzero hadd d) N n hn
  have hsum : ∀ k : ℕ, monicWeightSum (eulerPolynomialWeight ψ ε η d) k=
      eulerDegreeSum ψ ε η d k := fun k => (eulerDegreeSum_monic ψ ε η d k).symm
  simp_rw [hsum] at he
  exact he

/-- All five logarithmic coefficients follow from the finite
recurrence and actual degree truncation, without an Euler-product
assumption. The signs match the convention 1+A Z+B Z². -/
theorem euler_log_first_five (ψ ε η : K → ℂ) (d : K)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b) (hη1 : η 1=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) (N : ℕ) (hN : 5≤N) :
    let A := refinementA ψ ε η d
    let B := refinementC ψ ε d*gaussSumK η ψ
    let L := monicLogCoeff (eulerPolynomialWeight ψ ε η d) N
    L 1=A ∧ L 2=2*B-A^2 ∧ L 3=A^3-3*A*B ∧
    L 4= -A^4+4*A^2*B-2*B^2 ∧ L 5=A^5-5*A^3*B+5*A*B^2 := by
  dsimp only
  let A := refinementA ψ ε η d
  let B := refinementC ψ ε d*gaussSumK η ψ
  let L := monicLogCoeff (eulerPolynomialWeight ψ ε η d) N
  let E := eulerDegreeSum ψ ε η d
  have h0 : L 0=0 := monicLogCoeff_zero _ _
  have e0 : E 0=1 := eulerDegreeSum_zero ψ ε η d hzero hε hη1
  have e1 : E 1=A := eulerDegreeSum_one ψ ε η d
  have e2 : E 2=B := eulerDegreeSum_two ψ ε η d hadd
  have e3 : E 3=0 := eulerDegreeSum_high ψ ε η d 0 hadd hn
  have e4 : E 4=0 := eulerDegreeSum_high ψ ε η d 1 hadd hn
  have e5 : E 5=0 := eulerDegreeSum_high ψ ε η d 2 hadd hn
  have hr : ∀ n : ℕ, n≤5 →
      (n : ℂ)*E n=∑ m ∈ Finset.range (n+1), L m*E (n-m) :=
    fun n h => euler_log_recurrence ψ ε η d hε hη N n (h.trans hN) hzero hadd
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  have h4 := hr 4 (by decide)
  have h5 := hr 5 (by decide)
  norm_num [Finset.sum_range_succ,h0,e0,e1,e2,e3,e4,e5] at h1 h2 h3 h4 h5
  have l1 : L 1=A := by linear_combination -h1
  rw [l1] at h2 h3
  have l2 : L 2=2*B-A^2 := by linear_combination -h2
  rw [l2] at h3 h4
  have l3 : L 3=A^3-3*A*B := by linear_combination -h3
  rw [l3] at h4 h5
  have l4 : L 4= -A^4+4*A^2*B-2*B^2 := by linear_combination -h4
  rw [l4] at h5
  have l5 : L 5=A^5-5*A^3*B+5*A*B^2 := by linear_combination -h5
  exact ⟨l1,l2,l3,l4,l5⟩

theorem euler_log_five (ψ ε η : K → ℂ) (d : K)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b) (hη1 : η 1=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    monicLogCoeff (eulerPolynomialWeight ψ ε η d) 5 5=
      eulerPower 5 (refinementA ψ ε η d) (refinementC ψ ε d*gaussSumK η ψ) := by
  rw [eulerPower_five]
  exact (euler_log_first_five ψ ε η d hε hη hη1 hzero hadd hn 5 le_rfl).2.2.2.2

end EulerLogValues
end ApnRigidity
