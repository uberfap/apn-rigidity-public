import ApnRigidity.Section81Assembly
import ApnRigidity.KernelFourier

open scoped BigOperators Classical


namespace ApnRigidity

section MomentConvolution
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Additive convolution in characteristic two. Its Fourier row is
the product of the original rows. This works also at the trivial
Mellin frequency, without a nontrivial-character assumption. -/
noncomputable def momentConv (f h : K → ℂ) (t : K) : ℂ :=
  ∑ x : K, f x*h (t+x)

noncomputable def momentRow (ψ f : K → ℂ) (d : K) : ℂ :=
  ∑ x : K, f x*ψ (d*x)

theorem momentRow_conv (ψ f h : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) (d : K) :
    momentRow ψ (momentConv f h) d=momentRow ψ f d*momentRow ψ h d := by
  classical
  unfold momentRow momentConv
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have he := Equiv.sum_comp (translationEquivOC x)
    (fun y : K => f x*ψ (d*x)*(h y*ψ (d*y)))
  change (∑ t : K, f x*ψ (d*x)*(h (t+x)*ψ (d*(t+x))))=∑ y : K, f x*ψ (d*x)*(h y*ψ (d*y)) at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro t _
  have hp : ψ (d*x)*ψ (d*(t+x))=ψ (d*t) := by
    rw [← hadd,← mul_add]
    congr 1
    rw [add_comm t x,← add_assoc,add_self_charTwo,zero_add]
  calc
    _=f x*h (t+x)*ψ (d*t) := rfl
    _=f x*h (t+x)*(ψ (d*x)*ψ (d*(t+x))) := by rw [hp]
    _=_ := by ring

/-- All-frequency mixed moment with the actual refinement rows.
The exponent is one for the fourth and two for the sixth moment. -/
noncomputable def mixedRefinementMoment (ψ ε η ηi χ : K → ℂ) (n : ℕ) : ℂ :=
  ∑ d : K, refinementA ψ ε η d*
    refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*χ x) d*
    (refinementIntensity ψ ε η ηi d)^n

/-- The fourth/sixth moments combine linearly to give the actual
off-diagonal row of the fifth Euler coefficient. -/
theorem offDiagonalMoment_as_mixed (ψ ε η ηi χ : K → ℂ) :
    offDiagonalMoment ψ ε η ηi χ=
      mixedRefinementMoment ψ ε η ηi χ 2-5*mixedRefinementMoment ψ ε η ηi χ 1 := by
  unfold offDiagonalMoment mixedRefinementMoment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The four-factor additive Fourier expansion, with the single
constraint x1+x2=y1+y2 built into the two convolutions. -/
theorem mixedRefinementMoment_fourth_conv (ψ ε η ηi χ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    mixedRefinementMoment ψ ε η ηi χ 1=
      ∑ t : K, momentConv (fun x => η x*ε x) (fun x => η x*ε x) t*
        momentConv (fun x => ηi x*(ε x*ψ x))
          (fun x => (ηi x*χ x)*(ε x*ψ x)) t := by
  classical
  let f : K → ℂ := fun x => η x*ε x
  let h : K → ℂ := fun x => ηi x*(ε x*ψ x)
  let q : K → ℂ := fun x => (ηi x*χ x)*(ε x*ψ x)
  let s : ℂ := Fintype.card K
  have hs : s≠0 := by
    dsimp [s]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
  have he : s*mixedRefinementMoment ψ ε η ηi χ 1=
      ∑ d : K, momentRow ψ (momentConv f f) d*momentRow ψ (momentConv h q) d := by
    unfold mixedRefinementMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [momentRow_conv ψ f f hadd,momentRow_conv ψ h q hadd]
    change s*(refinementA ψ ε η d*
      refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*χ x) d*
      (refinementIntensity ψ ε η ηi d)^1)=_
    unfold refinementIntensity
    have hf : momentRow ψ f d=refinementA ψ ε η d := rfl
    have hh : momentRow ψ h d=refinementA ψ (fun x => ε x*ψ x) ηi d := rfl
    have hq : momentRow ψ q d=
        refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*χ x) d := rfl
    rw [hf,hh,hq]
    field_simp [hs] <;> ring
  change mixedRefinementMoment ψ ε η ηi χ 1=
    ∑ t : K, momentConv f f t*momentConv h q t
  apply mul_left_cancel₀ hs
  rw [he]
  exact refinement_parseval ψ (momentConv f f) (momentConv h q) hzero hadd hn

/-- The six-factor expansion uses the same additive convolution.
It retains precisely the factor |K|^{-1} in the sixth moment,
expressed here without division. -/
theorem mixedRefinementMoment_sixth_conv (ψ ε η ηi χ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    (Fintype.card K : ℂ)*mixedRefinementMoment ψ ε η ηi χ 2=
      ∑ t : K, momentConv (momentConv (fun x => η x*ε x) (fun x => η x*ε x))
          (fun x => η x*ε x) t*
        momentConv (momentConv (fun x => ηi x*(ε x*ψ x))
          (fun x => ηi x*(ε x*ψ x))) (fun x => (ηi x*χ x)*(ε x*ψ x)) t := by
  classical
  let f : K → ℂ := fun x => η x*ε x
  let h : K → ℂ := fun x => ηi x*(ε x*ψ x)
  let q : K → ℂ := fun x => (ηi x*χ x)*(ε x*ψ x)
  let s : ℂ := Fintype.card K
  have hs : s≠0 := by
    dsimp [s]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
  have he : s^2*mixedRefinementMoment ψ ε η ηi χ 2=
      ∑ d : K, momentRow ψ (momentConv (momentConv f f) f) d*
        momentRow ψ (momentConv (momentConv h h) q) d := by
    unfold mixedRefinementMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [momentRow_conv ψ (momentConv f f) f hadd,
      momentRow_conv ψ (momentConv h h) q hadd,
      momentRow_conv ψ f f hadd,momentRow_conv ψ h h hadd]
    have hf : momentRow ψ f d=refinementA ψ ε η d := rfl
    have hh : momentRow ψ h d=refinementA ψ (fun x => ε x*ψ x) ηi d := rfl
    have hq : momentRow ψ q d=
        refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*χ x) d := rfl
    rw [hf,hh,hq]
    unfold refinementIntensity
    field_simp [hs] <;> ring
  have hp := refinement_parseval ψ (momentConv (momentConv f f) f)
    (momentConv (momentConv h h) q) hzero hadd hn
  change _=s*(∑ t : K, momentConv (momentConv f f) f t*
    momentConv (momentConv h h) q t) at hp
  -- Cancel the common field-cardinality factor.
  change s*mixedRefinementMoment ψ ε η ηi χ 2=
    ∑ t : K, momentConv (momentConv f f) f t*momentConv (momentConv h h) q t
  apply mul_left_cancel₀ hs
  rw [← hp]
  calc
    _=s^2*mixedRefinementMoment ψ ε η ηi χ 2 := by ring
    _=_ := he

/-- The pair-refinement factor is determined by the product of the
two variables and their sum. -/
theorem refinement_pair_phase (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) (x y : K) :
    ε x*ε y=ε (x+y)*ψ (x*y) := by
  rw [hε.2]
  have hp : ψ (x*y)*ψ (x*y)=1 := by
    rw [← hadd,add_self_charTwo,hzero]
  calc
    _=ε x*ε y*1 := by ring
    _=ε x*ε y*(ψ (x*y)*ψ (x*y)) := by rw [hp]
    _=_ := by ring

/-- The explicit inverse refinement obeys the same quadratic law. -/
theorem refinement_dual_law (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    IsQuadraticRefinement ψ (fun x => ε x*ψ x) := by
  refine ⟨?_,?_⟩
  · change ε 0*ψ 0=1
    rw [hε.1,hzero,mul_one]
  · intro x y
    change ε (x+y)*ψ (x+y)=(ε x*ψ x)*(ε y*ψ y)*ψ (x*y)
    rw [hε.2,hadd x y]
    ring

/-- Translation invariance of J. This gives the missing scalar
fourth-moment kernel sum from the already audited cubic Mellin value. -/
theorem kernelJ_translate_one (χ : K → ℂ) (hχ0 : χ 0=0) (k : K) :
    kernelJ χ (k+1)=kernelJ χ k := by
  rw [kernelJ_complete χ hχ0,kernelJ_complete χ hχ0]
  have he := Equiv.sum_comp (translationEquivOC (1 : K))
    (fun x : K => χ (x*(x+1)/(x+(k+1))))
  change (∑ x : K, χ ((x+1)*(x+1+1)/(x+1+(k+1))))=_ at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  have hn : x+1+1=x := by rw [add_assoc,add_self_charTwo,add_zero]
  have hd : x+1+(k+1)=x+k := by
    rw [add_assoc x 1 (k+1),add_comm k 1,← add_assoc 1 1 k,
      add_self_charTwo,zero_add]
  rw [hn,hd,mul_comm (x+1) x]

theorem fourthKernel_nonzero_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    (∑ k ∈ (nonzeroK : Finset K), χ (1+k)*kernelJ χ k)=1-gaussSumK χ ψ := by
  classical
  have he := Equiv.sum_comp (translationEquivOC (1 : K))
    (fun k : K => χ k*kernelJ χ k)
  change (∑ k : K, χ (k+1)*kernelJ χ (k+1))=_ at he
  simp_rw [kernelJ_translate_one χ hχ0] at he
  unfold nonzeroK
  rw [nonzero_sum_complete]
  have hb : (∑ k : K, χ (1+k)*kernelJ χ k)= -gaussSumK χ ψ := by
    calc
      _=∑ k : K, χ (k+1)*kernelJ χ k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [add_comm 1 k]
      _=_ := he.trans (kernelJ_mellin χ ψ hχ0 hmul hcube hn
        hzero hadd hsquare hψn)
  rw [hb]
  simp [cubic_character_one χ hcube,kernelJ_zero χ hχ0 hmul hcube hn] <;> ring

theorem cubic_scale_square_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hsquare : ∀ a, ψ (a^2)=ψ a) (A : K) :
    (∑ u : K, χ u*ψ (u^2*A))=χ A*gaussSumK χ ψ := by
  classical
  let e : K ≃ K := Equiv.ofBijective (fun x => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  have he := Equiv.sum_comp e (fun x : K => (χ x)^2*ψ (A*x))
  change (∑ u : K, (χ (u^2))^2*ψ (A*u^2))=_ at he
  have hc : ∀ u : K, (χ (u^2))^2=χ u := by
    intro u
    rw [pow_two u,hmul u u,← pow_two (χ u),← pow_mul]
    exact character_four_eq χ hχ0 hmul hcube u
  simp_rw [hc] at he
  have he' : (∑ u : K, χ u*ψ (u^2*A))=∑ u : K, χ u*ψ (A*u^2) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [mul_comm (u^2) A]
  exact he'.trans (he.trans (gaussSum_scaled_square χ ψ hχ0 hmul hcube hn hzero hsquare A))

end MomentConvolution

section MomentContraction
variable {K I : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype I]

/-- Contract two ordinary Mellin transforms with the same character
index. Their arguments pair by inversion, not equality. -/
theorem mellinMoment_contraction (η ηi : I → K → ℂ) (B F : K → ℂ)
    (hη : ∀ i, IsInverseCharacterPair (η i) (ηi i))
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ i : I, η i a*ηi i b)=if a=b then (Fintype.card K : ℂ)-1 else 0) :
    (∑ i : I, mellinTransform (η i) B*mellinTransform (η i) F)=
      ((Fintype.card K : ℂ)-1)*
        (∑ k ∈ (nonzeroK : Finset K), B (1/k)*F k) := by
  classical
  have hB (i : I) : mellinTransform (η i) B=
      mellinTransform (ηi i) (fun k => B (1/k)) := by
    unfold mellinTransform
    rw [← reciprocal_nonzero_sum (fun k : K => η i k*B k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inverseCharacter_div (η i) (ηi i) (hη i) 1 k
      (Finset.mem_filter.mp hk).2,inverseCharacter_one (η i) (ηi i) (hη i),one_mul]
  simp_rw [hB]
  -- Expand only the second transform; retain the inverse row intact.
  have he : (∑ i : I, mellinTransform (ηi i) (fun k => B (1/k))*mellinTransform (η i) F)=
      ∑ k ∈ (nonzeroK : Finset K),
        (∑ i : I, mellinTransform (ηi i) (fun b => B (1/b))*η i k)*F k := by
    calc
      _=∑ i : I,∑ k ∈ (nonzeroK : Finset K),
          (mellinTransform (ηi i) (fun b => B (1/b))*η i k)*F k := by
        apply Finset.sum_congr rfl
        intro i _
        change mellinTransform (ηi i) (fun b => B (1/b))*
          (∑ k ∈ (nonzeroK : Finset K), η i k*F k)=_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _=_ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mellin_inversion_sum η ηi (fun b => B (1/b)) horth k
    (Finset.mem_filter.mp hk).2]
  ring

end MomentContraction
end ApnRigidity
