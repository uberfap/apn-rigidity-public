import ApnRigidity.RationalKernel

open scoped BigOperators Classical

namespace ApnRigidity

section PolynomialKernel
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_pk : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

def quadraticA (x : K) : K := x^2+x+1

noncomputable def polynomialP (χ : K → ℂ) (r : K) : ℂ :=
  ∑ x : K, χ (quadraticA x*(x^3+r)*((x+1)^3+r))

/-- The factorization used after the Artin–Schreier substitution.
The primitive cube root is needed only for the change from h to x,
not for this elementary polynomial identity. -/
theorem zPolynomial_factor (a z x : K) (hz : z=quadraticA x) :
    zPolynomial a z=(x^3+(a+1))*((x+1)^3+(a+1)) := by
  have h₂ : (2 : K) = 0 := two_zero_pk
  unfold quadraticA at hz
  have h₁ : zPolynomial a z=(a+z*x)*(a+z*(x+1)) := by
    unfold zPolynomial
    linear_combination z^2*hz+(z^2-a*z*x)*h₂
  have h₂' : a+z*x=(x+1)^3+(a+1) := by
    linear_combination x*hz-(x^2+x+1)*h₂
  have h₃ : a+z*(x+1)=x^3+(a+1) := by
    linear_combination (x+1)*hz+(x^2+x)*h₂
  rw [h₁,h₂',h₃,mul_comm]

theorem artinSchreier_translate_A (ω h : K) (hω : ω^2+ω+1=0) :
    h^2+h=quadraticA (h+ω) := by
  unfold quadraticA
  rw [square_add_charTwo]
  linear_combination -hω

/-- A complete sum with Artin–Schreier weights can be reindexed by
all h in the base field; the zero fibre is counted exactly. -/
theorem artinSchreier_sum (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (f : K → ℂ) :
    (∑ z : K, (1+ψ z)*f z)=∑ h : K, f (h^2+h) := by
  classical
  calc
    _ = ∑ z : K, ∑ _h ∈ (Finset.univ.filter (fun h : K => h^2+h=z)), f z := by
      apply Finset.sum_congr rfl
      intro z _
      have he : (Finset.univ.filter (fun h : K => h^2+h=z))=quadraticRoots 1 z := by
        ext h
        simp [quadraticRoots]
      rw [he,Finset.sum_const,nsmul_eq_mul,
        quadratic_card_character ψ hzero hadd hsquare hnontrivial 1 z one_ne_zero]
      simp
    _ = _ := Finset.sum_fiberwise' Finset.univ (fun h : K => h^2+h) f

/-- The final z-sum is exactly P_(a+1), not a sum over a larger
set of variables or a polynomial with omitted exceptional values. -/
theorem zPolynomial_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (ω a : K) (hω : ω^2+ω+1=0) :
    (∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
      (1+ψ z)*χ (z*zPolynomial a z))=polynomialP χ (a+1) := by
  classical
  have he :
      (∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
        (1+ψ z)*χ (z*zPolynomial a z))=
      ∑ z : K, (1+ψ z)*χ (z*zPolynomial a z) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ hz
    have hz0 : z=0 := by simpa using hz
    simp [hz0,hχ0]
  rw [he,artinSchreier_sum ψ hzero hadd hsquare hnontrivial]
  let e : K ≃ K :=
    { toFun := fun h => h+ω
      invFun := fun x => x-ω
      left_inv := fun h => add_sub_cancel_right h ω
      right_inv := fun x => sub_add_cancel x ω }
  calc
    _ = ∑ h : K, χ (quadraticA (h+ω)*((h+ω)^3+(a+1))*((h+ω+1)^3+(a+1))) := by
      apply Finset.sum_congr rfl
      intro h _
      have hz := artinSchreier_translate_A ω h hω
      rw [zPolynomial_factor a (h^2+h) (h+ω) hz,hz]
      congr 1
      ring
    _ = polynomialP χ (a+1) :=
      Equiv.sum_comp e (fun x : K => χ (quadraticA x*(x^3+(a+1))*((x+1)^3+(a+1))))

/-- The original F(k) is reduced to the complete polynomial correlation
for every k=γ² different from zero and one. The Gauss sum is explicit,
so this statement does not assume its numerical value or sign. -/
theorem kernelF_polynomial_reduction (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω γ : K) (hω : ω^2+ω+1=0) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    kernelF χ γ=χ (γ^2)*(polynomialP χ (1/γ^2)-gaussSumK χ ψ) := by
  classical
  rw [kernelF_rational_sum χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω γ hω hγ hγ1,
    rational_reciprocal_sum (fun t => rationalWeight χ ψ γ (rationalQ γ t)) γ
      (rationalLambda_ne_zero γ hγ hγ1)]
  have he :
      (∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
        rationalWeight χ ψ γ (rationalQ γ (inverseRationalT γ z))) =
      ∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
        χ (γ^2)*((1+ψ z)*χ (z*zPolynomial (rationalA γ) z)) := by
    apply Finset.sum_congr rfl
    intro z hz
    exact rationalQ_reciprocal_weight χ ψ hmul hcube hzero hadd hsquare ω γ z
      hω hγ hγ1 (Finset.mem_filter.mp hz).2
  rw [he,← Finset.mul_sum,
    zPolynomial_sum χ ψ hχ0 hzero hadd hsquare hψnontrivial ω (rationalA γ) hω]
  have ha : rationalA γ+1=1/γ^2 := by
    unfold rationalA
    linear_combination (two_zero_pk (K:=K))
  rw [ha]
  ring

end PolynomialKernel
end ApnRigidity
