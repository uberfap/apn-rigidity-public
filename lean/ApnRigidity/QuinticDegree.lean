import ApnRigidity.QuinticTraceNorm
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Polynomial.Roots

open scoped BigOperators Classical
open Function Polynomial

namespace ApnRigidity

section QuinticDegree
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

theorem quinticFrobenius_iterate (s i : ℕ) (x : L) :
    (fun z : L => z^s)^[i] x=x^(s^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,← pow_mul,pow_succ]

theorem quinticFrobenius_period (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) :
    Function.IsPeriodicPt (fun z : L => z^(4^j)) 5 x := by
  change (fun z : L => z^(4^j))^[5] x=x
  rw [quinticFrobenius_iterate,← hcard]
  exact FiniteField.pow_card x

theorem quinticFrobenius_minimalPeriod (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) (hx : x^(4^j) ≠ x) :
    Function.minimalPeriod (fun z : L => z^(4^j)) x=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply Function.minimalPeriod_eq_prime (quinticFrobenius_period j x hcard)
  exact hx

/-- All five conjugates of a nonfixed element are distinct. -/
theorem quintic_conjugates_injective (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) (hx : x^(4^j) ≠ x) :
    Function.Injective (fun i : Fin 5 => x^((4^j)^(i : ℕ))) := by
  intro i k he
  apply Fin.ext
  have hp := quinticFrobenius_minimalPeriod j x hcard hx
  have hi : (i : ℕ)<Function.minimalPeriod (fun z : L => z^(4^j)) x := by
    rw [hp]
    exact i.isLt
  have hk : (k : ℕ)<Function.minimalPeriod (fun z : L => z^(4^j)) x := by
    rw [hp]
    exact k.isLt
  apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hk).mp
  rw [quinticFrobenius_iterate,quinticFrobenius_iterate]
  exact he

theorem quintic_trace_zero_nonfixed (j : ℕ) (x : L)
    (hx : x ≠ 0) (ht : quinticT (4^j) x=0) :
    x^(4^j) ≠ x := by
  intro h
  rw [quinticT_fixed_scalar _ _ h] at ht
  exact hx ht

/-- A nonzero trace-zero element cannot be a root of a monic cubic
whose coefficients are Frobenius fixed. The proof uses the actual
five conjugates and the elementary polynomial root bound. -/
theorem quintic_trace_zero_not_cubic (j : ℕ) (x c d : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hx : x ≠ 0) (ht : quinticT (4^j) x=0)
    (hc : c^(4^j)=c) (hd : d^(4^j)=d) :
    x^3+c*x+d ≠ 0 := by
  classical
  intro he
  let p : L[X] := X^3+C c*X+C d
  have hp : p ≠ 0 := by
    intro hz
    have hh := congrArg (fun q : L[X] => q.coeff 3) hz
    simp [p,Polynomial.coeff_add,Polynomial.coeff_C_mul] at hh
  have hpdeg : p.natDegree ≤ 3 := by
    dsimp [p]
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_C_mul_le c X).trans (by simp)
    · simp
  let S : Finset L := Finset.univ.image (fun i : Fin 5 => x^((4^j)^(i : ℕ)))
  have hS : S.card=5 := by
    unfold S
    rw [Finset.card_image_of_injective _ (quintic_conjugates_injective j x hcard
      (quintic_trace_zero_nonfixed j x hx ht))]
    simp
  have hsub : S ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
    change p.eval (x^((4^j)^(i : ℕ)))=0
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    have h := congrArg (fun z : L => z^((4^j)^(i : ℕ))) he
    have hn : (4^j)^((i : ℕ)) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by decide))
    change (x^3+c*x+d)^((4^j)^(i : ℕ))=0^((4^j)^(i : ℕ)) at h
    rw [quintic_conjugate_add,quintic_conjugate_add,mul_pow,← pow_mul,
      Nat.mul_comm 3 ((4^j)^((i : ℕ))),pow_mul,
      fixed_pow_iterate _ _ c hc,fixed_pow_iterate _ _ d hd,zero_pow hn] at h
    exact h
  have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le p.roots)
  have hle' := hle.trans ((Polynomial.card_roots' p).trans hpdeg)
  rw [hS] at hle'
  omega

end QuinticDegree
end ApnRigidity
