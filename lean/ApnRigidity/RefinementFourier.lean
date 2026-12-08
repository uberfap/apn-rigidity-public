import ApnRigidity.WalshMoments
import ApnRigidity.OrdinaryCorrelation

open scoped BigOperators Classical

namespace ApnRigidity

section RefinementFourier
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- The quadratic refinement law of the degree-two Euler weight. -/
def IsQuadraticRefinement (ψ ε : K → ℂ) : Prop :=
  ε 0=1 ∧ ∀ x y, ε (x+y)=ε x*ε y*ψ (x*y)

noncomputable def refinementC (ψ ε : K → ℂ) (d : K) : ℂ :=
  ∑ x : K, ε x*ψ (d*x)

noncomputable def refinementA (ψ ε η : K → ℂ) (d : K) : ℂ :=
  ∑ x : K, η x*ε x*ψ (d*x)

theorem refinement_square (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (x : K) :
    (ε x)^2=ψ x := by
  have he := hε.2 x x
  rw [add_self_charTwo,hε.1,← pow_two,← pow_two x,hsquare] at he
  have hp : (ψ x)^2=1 := by rw [pow_two,← hadd,add_self_charTwo,hzero]
  linear_combination -(ψ x)*he-(ε x)^2*hp

theorem refinement_inverse (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (x : K) :
    ε x*(ε x*ψ x)=1 := by
  have hp := refinement_square ψ ε hε hzero hadd hsquare x
  rw [← mul_assoc,← pow_two,hp,← hadd,add_self_charTwo,hzero]

/-- Completing the square in the quadratic refinement Fourier row. -/
theorem refinementC_translate (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (d : K) :
    refinementC ψ ε d=refinementC ψ ε 0*(ε d*ψ d) := by
  classical
  have he : ε d*refinementC ψ ε d=refinementC ψ ε 0 := by
    unfold refinementC
    rw [Finset.mul_sum]
    simp only [zero_mul,hzero,mul_one]
    calc
      _ = ∑ x : K, ε (x+d) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hε.2,mul_comm x d]
        ring
      _ = _ := Equiv.sum_comp (translationEquivOC d) ε
  have hi := refinement_inverse ψ ε hε hzero hadd hsquare d
  calc
    _ = (ε d*refinementC ψ ε d)*(ε d*ψ d) := by
      calc
        _ = refinementC ψ ε d*1 := by ring
        _ = _ := by rw [← hi]; ring
    _ = _ := by rw [he]

/-- The square of the constant refinement row is the exact Gauss
factor s*epsilon(1), without a complex square-root choice. -/
theorem refinementC_zero_square (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1) :
    (refinementC ψ ε 0)^2=(Fintype.card K : ℂ)*ε 1 := by
  classical
  unfold refinementC
  simp only [zero_mul,hzero,mul_one]
  rw [pow_two,Finset.sum_mul]
  have he : (∑ x : K, ε x*(∑ y : K, ε y))=
      ∑ x : K, ∑ z : K, ε z*ψ ((1+z)*x) := by
    apply Finset.sum_congr rfl
    intro x _
    have ht := Equiv.sum_comp (translationEquivOC x) ε
    change (∑ z : K, ε (z+x))=∑ y : K, ε y at ht
    rw [← ht,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [hε.2 z x,add_mul,one_mul,hadd]
    calc
      _ = ε z*((ε x)^2*ψ (z*x)) := by ring
      _ = _ := by rw [refinement_square ψ ε hε hzero hadd hsquare]
  rw [he,Finset.sum_comm]
  have hsum : (∑ z : K, ∑ x : K, ε z*ψ ((1+z)*x))=
      ∑ z : K, if z=1 then (Fintype.card K : ℂ)*ε z else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum]
    by_cases hz : z=1
    · subst z
      simp [add_self_charTwo,hzero,mul_comm]
    · have hnz : 1+z≠0 := by
        simpa only [add_comm] using add_one_ne_zero_charTwo hz
      rw [additive_sum_zero_scaled ψ hadd hn _ hnz,if_neg hz,mul_zero]
  rw [hsum]
  simp

theorem refinementC_square (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1) (d : K) :
    (refinementC ψ ε d)^2=(Fintype.card K : ℂ)*ε 1*ψ d := by
  rw [refinementC_translate ψ ε hε hzero hadd hsquare,
    mul_pow,mul_pow,refinementC_zero_square ψ ε hε hzero hadd hsquare hn,
    refinement_square ψ ε hε hzero hadd hsquare d,
    show (ψ d)^2=1 by rw [pow_two,← hadd,add_self_charTwo,hzero],mul_one]

/-- Fourier inversion in characteristic two in its bilinear form.
Using two arbitrary rows avoids any hidden conjugation convention. -/
theorem refinement_parseval (ψ : K → ℂ) (f h : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    (∑ d : K, (∑ x : K, f x*ψ (d*x))*(∑ y : K, h y*ψ (d*y)))=
      (Fintype.card K : ℂ)*(∑ x : K, f x*h x) := by
  classical
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he :
      (∑ x : K, ∑ d : K, ∑ y : K, f x*ψ (d*x)*(h y*ψ (d*y)))=
      ∑ x : K, ∑ y : K, f x*h y*(∑ d : K, ψ (d*(x+y))) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_add,hadd]
    ring
  rw [he]
  apply Finset.sum_congr rfl
  intro x _
  have hs : (∑ y : K, f x*h y*(∑ d : K, ψ (d*(x+y))))=
      ∑ y : K, if y=x then (Fintype.card K : ℂ)*(f x*h x) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    rw [additive_sum_diagonal ψ hzero hadd hn]
    by_cases hxy : y=x
    · subst y
      simp [add_self_charTwo,mul_comm]
    · have hne : x+y≠0 := add_ne_zero_of_ne_charTwo (Ne.symm hxy)
      simp [hne,hxy]
  rw [hs]
  simp

/-- The exact off-diagonal Parseval cancellation used in §81.
The dual row is explicitly written as etaInv*chi*epsilonInv. -/
theorem refinement_off_diagonal (ψ ε η ηInv χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1)
    (hχ0 : χ 0=0) (hχsum : (∑ x : K, χ x)=0)
    (hη : ∀ x : K, x≠0 → η x*ηInv x=1) :
    (∑ d : K, refinementA ψ ε η d*
      refinementA ψ (fun x => ε x*ψ x) (fun x => ηInv x*χ x) d)=0 := by
  classical
  unfold refinementA
  have he := refinement_parseval ψ (fun x => η x*ε x)
    (fun x => ηInv x*χ x*(ε x*ψ x)) hzero hadd hn
  change _=(Fintype.card K : ℂ)*
    (∑ x : K, η x*ε x*(ηInv x*χ x*(ε x*ψ x))) at he
  rw [he]
  have hs : (∑ x : K, η x*ε x*(ηInv x*χ x*(ε x*ψ x)))=∑ x : K, χ x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x=0
    · simp [hx,hχ0]
    · calc
        _ = (η x*ηInv x)*(ε x*(ε x*ψ x))*χ x := by ring
        _ = _ := by rw [hη x hx,refinement_inverse ψ ε hε hzero hadd hsquare,
          one_mul,one_mul]
  rw [hs,hχsum,mul_zero]

end RefinementFourier
end ApnRigidity
