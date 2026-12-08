import ApnRigidity.EulerPolynomialWeight
import ApnRigidity.MellinEulerAlgebra

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section EulerDegreeSum
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def eulerDegreeSum (ψ ε η : K → ℂ) (d : K) (n : ℕ) : ℂ :=
  ∑ f : Fin n → K, eulerPolynomialWeight ψ ε η d (monicCoeffPoly n f)

theorem eulerDegreeSum_one (ψ ε η : K → ℂ) (d : K) :
    eulerDegreeSum ψ ε η d 1=refinementA ψ ε η d := by
  classical
  let e : K ≃ (Fin 1 → K) :=
    { toFun := fun a _ => a
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        funext i
        have hi : i=0 := Subsingleton.elim _ _
        rw [hi] }
  unfold eulerDegreeSum refinementA
  have he := Equiv.sum_comp e (fun f : Fin 1 → K =>
    eulerPolynomialWeight ψ ε η d (monicCoeffPoly 1 f))
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  let f : Fin 1 → K := fun _ => a
  change eulerPolynomialWeight ψ ε η d (monicCoeffPoly 1 f)=_
  have h0 : (monicCoeffPoly 1 f).coeff 0=a :=
    monicCoeffPoly_coeff_lt 1 f 0
  have h1 := eulerCoeff1_of_degree (monicCoeffPoly 1 f) 1 (by decide)
    (monicCoeffPoly_natDegree 1 f)
  have h2 := eulerCoeff2_degree_one (monicCoeffPoly 1 f) (monicCoeffPoly_natDegree 1 f)
  unfold eulerPolynomialWeight
  rw [h1,h2]
  norm_num only [Nat.sub_self,zero_add]
  rw [h0]

/-- At degree two the constant coefficient and the second elementary
coefficient coincide. The actual coefficient sum factors as C_d G_eta. -/
theorem eulerDegreeSum_two (ψ ε η : K → ℂ) (d : K)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    eulerDegreeSum ψ ε η d 2=refinementC ψ ε d*gaussSumK η ψ := by
  classical
  let e : K×K ≃ (Fin 2 → K) :=
    { toFun := fun p i => if i=0 then p.2 else p.1
      invFun := fun f => (f 1,f 0)
      left_inv := by
        intro p
        simp
      right_inv := by
        intro f
        funext i
        have hi : i=0 ∨ i=1 := by
          have h := i.isLt
          have hv : i.val=0 ∨ i.val=1 := by omega
          exact hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
        rcases hi with rfl | rfl <;> simp }
  unfold eulerDegreeSum
  have he := Equiv.sum_comp e (fun f : Fin 2 → K =>
    eulerPolynomialWeight ψ ε η d (monicCoeffPoly 2 f))
  rw [← he]
  have hterm : ∀ p : K×K, eulerPolynomialWeight ψ ε η d (monicCoeffPoly 2 (e p))=
      (ε p.1*ψ (d*p.1))*(η p.2*ψ p.2) := by
    intro p
    have h0 : (monicCoeffPoly 2 (e p)).coeff 0=p.2 := by
      rw [show (0 : ℕ)=(0 : Fin 2).val by decide,monicCoeffPoly_coeff_lt]
      simp [e]
    have h1 : (monicCoeffPoly 2 (e p)).coeff 1=p.1 := by
      rw [show (1 : ℕ)=(1 : Fin 2).val by decide,monicCoeffPoly_coeff_lt]
      simp [e]
    unfold eulerPolynomialWeight
    rw [eulerCoeff1_of_degree _ 2 (by decide) (monicCoeffPoly_natDegree 2 _),
      eulerCoeff2_of_degree _ 2 (by decide) (monicCoeffPoly_natDegree 2 _)]
    norm_num only [show (2 : ℕ)-1=1 by decide,show (2 : ℕ)-2=0 by decide]
    rw [h0,h1,hadd]
    ring
  have hsum : (∑ p : K×K, eulerPolynomialWeight ψ ε η d (monicCoeffPoly 2 (e p)))=
      ∑ p : K×K, (ε p.1*ψ (d*p.1))*(η p.2*ψ p.2) := by
    apply Finset.sum_congr rfl
    intro p _
    exact hterm p
  rw [hsum]
  unfold refinementC gaussSumK
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-- Translation of one coefficient is a permutation of the entire
monic coefficient space. Characteristic two makes it involutive. -/
def coefficientTranslate (n : ℕ) (i : Fin n) (t : K) : (Fin n → K) ≃ (Fin n → K) :=
  { toFun := fun f k => if k=i then f k+t else f k
    invFun := fun f k => if k=i then f k+t else f k
    left_inv := by
      intro f
      funext k
      by_cases h : k=i
      · simp [h,add_assoc,add_self_charTwo]
      · simp [h]
    right_inv := by
      intro f
      funext k
      by_cases h : k=i
      · simp [h,add_assoc,add_self_charTwo]
      · simp [h] }

/-- In every degree n+3, the second coefficient is independent of
the first and constant coefficients. Translating that coefficient
by a nontrivial additive phase annihilates the total sum. -/
theorem eulerDegreeSum_high (ψ ε η : K → ℂ) (d : K) (n : ℕ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    eulerDegreeSum ψ ε η d (n+3)=0 := by
  classical
  obtain ⟨t,ht⟩ := hn
  let i : Fin (n+3) := ⟨n+1,by omega⟩
  let k : Fin (n+3) := ⟨n+2,by omega⟩
  let o : Fin (n+3) := ⟨0,by omega⟩
  let e := coefficientTranslate (n+3) i t
  let w : (Fin (n+3) → K) → ℂ := fun f =>
    eulerPolynomialWeight ψ ε η d (monicCoeffPoly (n+3) f)
  have hweight : ∀ f : Fin (n+3) → K,
      w f=η (f o)*ε (f k)*ψ (f i+d*f k) := by
    intro f
    unfold w eulerPolynomialWeight
    rw [eulerCoeff1_of_degree _ (n+3) (by omega) (monicCoeffPoly_natDegree _ _),
      eulerCoeff2_of_degree _ (n+3) (by omega) (monicCoeffPoly_natDegree _ _)]
    have hk : (n+3)-1=(k : ℕ) := by rfl
    have hi : (n+3)-2=(i : ℕ) := by rfl
    rw [hk,hi,show (0 : ℕ)=(o : ℕ) by rfl,
      monicCoeffPoly_coeff_lt,monicCoeffPoly_coeff_lt,monicCoeffPoly_coeff_lt]
  have hki : k≠i := by
    intro h
    have hh := congrArg Fin.val h
    change n+2=n+1 at hh
    omega
  have hoi : o≠i := by
    intro h
    have hh := congrArg Fin.val h
    change 0=n+1 at hh
    omega
  have hterm : ∀ f : Fin (n+3) → K, w (e f)=ψ t*w f := by
    intro f
    rw [hweight,hweight]
    change η (if o=i then f o+t else f o)*ε (if k=i then f k+t else f k)*
      ψ ((if i=i then f i+t else f i)+d*(if k=i then f k+t else f k))=_
    simp only [if_neg hoi,if_neg hki,if_pos rfl,if_true]
    rw [show f i+t+d*f k=(f i+d*f k)+t by ring,hadd]
    ring
  have he := Equiv.sum_comp e w
  simp_rw [hterm] at he
  rw [← Finset.mul_sum] at he
  have hp : (ψ t-1)*(∑ f : Fin (n+3) → K,w f)=0 := by linear_combination he
  change (∑ f : Fin (n+3) → K,w f)=0
  exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr ht)

/-- Degree zero is the constant monic polynomial 1, with weight 1. -/
theorem eulerDegreeSum_zero (ψ ε η : K → ℂ) (d : K)
    (hzero : ψ 0=1) (hε : IsQuadraticRefinement ψ ε) (hη1 : η 1=1) :
    eulerDegreeSum ψ ε η d 0=1 := by
  classical
  have hpoly : ∀ f : Fin 0 → K, monicCoeffPoly 0 f=1 := by
    intro f
    simp [monicCoeffPoly]
  unfold eulerDegreeSum
  simp_rw [hpoly]
  have hweight : eulerPolynomialWeight ψ ε η d (1 : K[X])=1 := by
    have h1 : eulerCoeff1 (1 : K[X])=0 := by
      unfold eulerCoeff1
      rw [Polynomial.coeff_reverse,Polynomial.natDegree_one,Polynomial.revAt_eq_self_of_lt (by decide : 0<1)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_one]; decide)
    have h2 : eulerCoeff2 (1 : K[X])=0 := by
      unfold eulerCoeff2
      rw [Polynomial.coeff_reverse,Polynomial.natDegree_one,Polynomial.revAt_eq_self_of_lt (by decide : 0<2)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_one]; decide)
    simp only [eulerPolynomialWeight,Polynomial.coeff_one_zero,h1,h2,mul_zero,add_zero,hε.1,hzero,hη1,one_mul]
  rw [hweight]
  simp

/-- All actual monic coefficient sums are concentrated in degrees
zero, one and two. The remaining Euler-product identification
must still connect these sums to extension-field points. -/
theorem eulerDegreeSum_truncated (ψ ε η : K → ℂ) (d : K) (n : ℕ)
    (hε : IsQuadraticRefinement ψ ε) (hη1 : η 1=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    eulerDegreeSum ψ ε η d n=
      if n=0 then 1 else if n=1 then refinementA ψ ε η d else
      if n=2 then refinementC ψ ε d*gaussSumK η ψ else 0 := by
  rcases n with _ | n
  · simpa using eulerDegreeSum_zero ψ ε η d hzero hε hη1
  rcases n with _ | n
  · simpa using eulerDegreeSum_one ψ ε η d
  rcases n with _ | n
  · simpa using eulerDegreeSum_two ψ ε η d hadd
  · have h : n+1+1+1=n+3 := by omega
    rw [h,eulerDegreeSum_high ψ ε η d n hadd hn]
    have h0 : n+3≠0 := by omega
    have h1 : n+3≠1 := by omega
    have h2 : n+3≠2 := by omega
    simp [h0,h1,h2]

end EulerDegreeSum
end ApnRigidity
