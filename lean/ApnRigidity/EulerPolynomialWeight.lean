import ApnRigidity.RefinementFourier
import Mathlib.Algebra.Polynomial.Reverse

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section EulerWeight
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- First and second elementary coefficients of a monic polynomial,
including degree one where the second coefficient is zero. -/
noncomputable def eulerCoeff1 (p : K[X]) : K := p.reverse.coeff 1
noncomputable def eulerCoeff2 (p : K[X]) : K := p.reverse.coeff 2

theorem eulerCoeff1_mul (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    eulerCoeff1 (p*q)=eulerCoeff1 p+eulerCoeff1 q := by
  unfold eulerCoeff1
  rw [Polynomial.reverse_mul_of_domain,Polynomial.mul_coeff_one,
    Polynomial.coeff_zero_reverse,Polynomial.coeff_zero_reverse,
    hp.leadingCoeff,hq.leadingCoeff,one_mul,mul_one,add_comm]

theorem eulerCoeff2_mul (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    eulerCoeff2 (p*q)=eulerCoeff2 p+eulerCoeff2 q+eulerCoeff1 p*eulerCoeff1 q := by
  unfold eulerCoeff1 eulerCoeff2
  rw [Polynomial.reverse_mul_of_domain,Polynomial.coeff_mul]
  have h : Finset.antidiagonal 2 = ({(0,2),(1,1),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [h]
  norm_num [Polynomial.coeff_zero_reverse,hp.leadingCoeff,hq.leadingCoeff]
  <;> ring

theorem eulerCoeff1_of_degree (p : K[X]) (n : ℕ) (hn : 1≤n)
    (hp : p.natDegree=n) :
    eulerCoeff1 p=p.coeff (n-1) := by
  unfold eulerCoeff1
  rw [Polynomial.coeff_reverse,hp,Polynomial.revAt_le hn]

theorem eulerCoeff2_of_degree (p : K[X]) (n : ℕ) (hn : 2≤n)
    (hp : p.natDegree=n) :
    eulerCoeff2 p=p.coeff (n-2) := by
  unfold eulerCoeff2
  rw [Polynomial.coeff_reverse,hp,Polynomial.revAt_le hn]

theorem eulerCoeff2_degree_one (p : K[X]) (hp : p.natDegree=1) :
    eulerCoeff2 p=0 := by
  unfold eulerCoeff2
  rw [Polynomial.coeff_reverse,hp,Polynomial.revAt_eq_self_of_lt (by decide : 1<2)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The genuine polynomial weight, not a formal independent variable.
Vanishing at a zero constant coefficient will be imposed by eta. -/
noncomputable def eulerPolynomialWeight (ψ ε η : K → ℂ) (d : K) (p : K[X]) : ℂ :=
  η (p.coeff 0)*ε (eulerCoeff1 p)*ψ (eulerCoeff2 p+d*eulerCoeff1 p)

/-- The refinement cross term cancels the second-coefficient cross
term under polynomial multiplication. -/
theorem eulerPolynomialWeight_mul (ψ ε η : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (d : K) (p q : K[X]) (hp : p.Monic) (hq : q.Monic) :
    eulerPolynomialWeight ψ ε η d (p*q)=
      eulerPolynomialWeight ψ ε η d p*eulerPolynomialWeight ψ ε η d q := by
  unfold eulerPolynomialWeight
  rw [Polynomial.mul_coeff_zero,hη,eulerCoeff1_mul p q hp hq,
    eulerCoeff2_mul p q hp hq,hε.2]
  let a := eulerCoeff1 p
  let b := eulerCoeff1 q
  let c := eulerCoeff2 p
  let e := eulerCoeff2 q
  change η (p.coeff 0)*η (q.coeff 0)*(ε a*ε b*ψ (a*b))*
    ψ (c+e+a*b+d*(a+b))=
      η (p.coeff 0)*ε a*ψ (c+d*a)*(η (q.coeff 0)*ε b*ψ (e+d*b))
  rw [show c+e+a*b+d*(a+b)=(c+d*a)+(e+d*b)+a*b by ring,
    hadd ((c+d*a)+(e+d*b)) (a*b),hadd (c+d*a) (e+d*b)]
  have hs : (ψ (a*b))^2=1 := by rw [pow_two,← hadd,add_self_charTwo,hzero]
  linear_combination (η (p.coeff 0)*η (q.coeff 0)*ε a*ε b*ψ (c+d*a)*ψ (e+d*b))*hs

/-- A fixed degree monic polynomial is encoded by its lower
coefficients. The leading coefficient is exactly one. -/
noncomputable def monicCoeffPoly (n : ℕ) (f : Fin n → K) : K[X] :=
  X^n+∑ i : Fin n, C (f i)*X^(i : ℕ)

theorem monicCoeffPoly_coeff_lt (n : ℕ) (f : Fin n → K) (i : Fin n) :
    (monicCoeffPoly n f).coeff i=f i := by
  classical
  unfold monicCoeffPoly
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_neg (Nat.ne_of_lt i.isLt),
    zero_add,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hne : (i : ℕ)≠(j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [hne]
  · simp

theorem monicCoeffPoly_coeff_top (n : ℕ) (f : Fin n → K) :
    (monicCoeffPoly n f).coeff n=1 := by
  classical
  unfold monicCoeffPoly
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow_self,Polynomial.finset_sum_coeff]
  have hz : (∑ i : Fin n, (C (f i)*X^(i : ℕ) : K[X]).coeff n)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow,if_neg (Nat.ne_of_gt i.isLt)]
  rw [hz,add_zero]

theorem monicCoeffPoly_coeff_gt (n : ℕ) (f : Fin n → K) (m : ℕ) (hm : n<m) :
    (monicCoeffPoly n f).coeff m=0 := by
  classical
  unfold monicCoeffPoly
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_neg (Nat.ne_of_gt hm),
    zero_add,Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow,if_neg (Nat.ne_of_gt (i.isLt.trans hm))]

theorem monicCoeffPoly_natDegree (n : ℕ) (f : Fin n → K) :
    (monicCoeffPoly n f).natDegree=n := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      (fun m hm => monicCoeffPoly_coeff_gt n f m hm)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [monicCoeffPoly_coeff_top]
    exact one_ne_zero

theorem monicCoeffPoly_monic (n : ℕ) (f : Fin n → K) :
    (monicCoeffPoly n f).Monic := by
  unfold Polynomial.Monic
  rw [← Polynomial.coeff_natDegree,monicCoeffPoly_natDegree,monicCoeffPoly_coeff_top]

theorem monicCoeffPoly_injective (n : ℕ) :
    Function.Injective (monicCoeffPoly (K:=K) n) := by
  intro f g h
  funext i
  have he := congrArg (fun p : K[X] => p.coeff i) h
  simpa only [monicCoeffPoly_coeff_lt] using he

theorem monicCoeffPoly_recover (n : ℕ) (p : K[X]) (hp : p.Monic)
    (hn : p.natDegree=n) :
    monicCoeffPoly n (fun i : Fin n => p.coeff i)=p := by
  ext m
  rcases lt_trichotomy m n with h | h | h
  · exact monicCoeffPoly_coeff_lt n _ ⟨m,h⟩
  · subst m
    rw [monicCoeffPoly_coeff_top,← hn,hp.coeff_natDegree]
  · rw [monicCoeffPoly_coeff_gt n _ m h]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hn.symm ▸ h)).symm

/-- Bijection with the actual set of monic polynomials of degree n. -/
noncomputable def monicCoefficientEquiv (n : ℕ) :
    (Fin n → K) ≃ {p : K[X] // p.Monic ∧ p.natDegree=n} where
  toFun f := ⟨monicCoeffPoly n f,monicCoeffPoly_monic n f,monicCoeffPoly_natDegree n f⟩
  invFun p i := p.val.coeff i
  left_inv f := by funext i; exact monicCoeffPoly_coeff_lt n f i
  right_inv p := Subtype.ext (monicCoeffPoly_recover n p.val p.property.1 p.property.2)

end EulerWeight
end ApnRigidity
