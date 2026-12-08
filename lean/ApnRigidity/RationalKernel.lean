import ApnRigidity.CharacterFilter

open scoped BigOperators Classical

namespace ApnRigidity

section RationalKernel
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_rk : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

def rationalQ (γ t : K) : K := (t^3+γ)/(t+γ)

def rationalWeight (χ ψ : K → ℂ) (γ q : K) : ℂ :=
  (1+ψ (q/γ^2))*χ q

noncomputable def gaussSumK (χ ψ : K → ℂ) : ℂ :=
  ∑ x : K, χ x*ψ x

theorem add_ne_zero_of_ne_charTwo {a b : K} (h : a ≠ b) : a+b ≠ 0 := by
  intro he
  apply h
  linear_combination he-b*(two_zero_rk (K:=K))

theorem cubic_parameter_excluded (γ q : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    γ^3+q*γ ≠ γ*(q+1) := by
  intro h
  have hp : γ*(γ^2-1)=0 := by linear_combination h
  have hh : γ^2=1 := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hγ)
  apply hγ1
  apply eq_of_square_eq_charTwo
  simpa only [one_pow] using hh

theorem rationalQ_iff (γ t q : K) (ht : t ≠ γ) :
    t^3+q*t=γ*(q+1) ↔ rationalQ γ t=q := by
  unfold rationalQ
  rw [div_eq_iff (add_ne_zero_of_ne_charTwo ht)]
  have h₂ : (2 : K) = 0 := two_zero_rk
  constructor <;> intro h <;> linear_combination -h+(t^3-γ*q)*h₂

/-- All roots of the cubic, reindexed by their uniquely determined
parameter q. The excluded value t=γ has no root for any q. -/
theorem rational_root_reindex (f : K → ℂ) (γ : K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    (∑ q : K, f q*((cubicRoots q (γ*(q+1))).card : ℂ)) =
      ∑ t ∈ Finset.univ.filter (fun t : K => t ≠ γ), f (rationalQ γ t) := by
  classical
  let T : Finset K := Finset.univ.filter (fun t : K => t ≠ γ)
  have he : ∀ q : K, T.filter (fun t => rationalQ γ t=q)=
      cubicRoots q (γ*(q+1)) := by
    intro q
    ext t
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,mem_cubicRoots]
    constructor
    · rintro ⟨ht,hq⟩
      exact (rationalQ_iff γ t q ht).mpr hq
    · intro h
      have ht : t ≠ γ := by
        intro he
        subst t
        exact cubic_parameter_excluded γ q hγ hγ1 h
      exact ⟨ht,(rationalQ_iff γ t q ht).mp h⟩
  calc
    _ = ∑ q : K, ∑ _t ∈ T.filter (fun t => rationalQ γ t=q), f q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [he,Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := Finset.sum_fiberwise' T (rationalQ γ) f

set_option maxHeartbeats 1500000 in
theorem rationalWeight_sum (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (γ : K) (hγ : γ ≠ 0) :
    (∑ q : K, rationalWeight χ ψ γ q)=χ (γ^2)*gaussSumK χ ψ := by
  classical
  obtain ⟨c,hc,hn⟩ := hnontrivial
  have horth := multiplicative_sum_zero χ hmul c hc hn
  have heq : (∑ q : K, rationalWeight χ ψ γ q) =
      (∑ q : K, (χ q + ψ (q/γ^2)*χ q)) := by
    apply Finset.sum_congr rfl
    intro q _
    unfold rationalWeight
    ring
  rw [heq,Finset.sum_add_distrib,horth,zero_add]
  have hk := pow_ne_zero 2 hγ
  let e : K ≃ K :=
    { toFun := fun x => γ^2*x
      invFun := fun x => x/γ^2
      left_inv := fun x => by field_simp [hk,hγ] <;> ring
      right_inv := fun x => by field_simp [hk,hγ] <;> ring }
  calc
    _ = ∑ x : K, ψ ((γ^2*x)/γ^2)*χ (γ^2*x) :=
      (Equiv.sum_comp e (fun x : K => ψ (x/γ^2)*χ x)).symm
    _ = ∑ x : K, χ (γ^2)*(χ x*ψ x) := by
      apply Finset.sum_congr rfl
      intro x _
      have hx : γ^2*x/γ^2=x := by field_simp [hk,hγ] <;> ring
      rw [hx,hmul (γ^2) x]
      ring
    _ = _ := by rw [← Finset.mul_sum,gaussSumK]

/-- The subtracted constant in n(q)-1 is exactly the cubic Gauss sum. -/
theorem kernelF_rational_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω γ : K) (hω : ω^2+ω+1=0) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    kernelF χ γ =
      (∑ t ∈ Finset.univ.filter (fun t : K => t ≠ γ),
        rationalWeight χ ψ γ (rationalQ γ t)) - χ (γ^2)*gaussSumK χ ψ := by
  classical
  rw [kernelF_cubic_filter χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial ω γ hω hγ hγ1]
  have he :
      (∑ q ∈ Finset.univ.filter (fun q : K => q ≠ 0),
        rationalWeight χ ψ γ q*(((cubicRoots q (γ*(q+1))).card : ℂ)-1)) =
      ∑ q : K, rationalWeight χ ψ γ q*(((cubicRoots q (γ*(q+1))).card : ℂ)-1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hq
    have hz : q=0 := by simpa using hq
    simp [hz,rationalWeight,hχ0]
  change (∑ q ∈ Finset.univ.filter (fun q : K => q ≠ 0),
    rationalWeight χ ψ γ q*(((cubicRoots q (γ*(q+1))).card : ℂ)-1)) = _
  rw [he]
  simp_rw [mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,rational_root_reindex (rationalWeight χ ψ γ) γ hγ hγ1,
    rationalWeight_sum χ ψ hmul hχnontrivial γ hγ]

def rationalLambda (γ : K) : K := γ+1/γ

def rationalA (γ : K) : K := 1+1/γ^2

def inverseRationalT (γ z : K) : K := γ+rationalLambda γ/z

def zPolynomial (a z : K) : K := z^3+z^2+a*z+a^2

theorem rationalLambda_ne_zero (γ : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    rationalLambda γ ≠ 0 := by
  intro h
  have hh : γ*rationalLambda γ=γ^2+1 := by
    unfold rationalLambda
    field_simp [hγ] <;> ring
  rw [h,mul_zero] at hh
  have h₂ : (2 : K) = 0 := two_zero_rk
  have hs : γ^2=1 := by linear_combination -hh-h₂
  apply hγ1
  apply eq_of_square_eq_charTwo
  simpa only [one_pow] using hs

theorem rationalQ_division (γ t : K) (hγ : γ ≠ 0) (ht : t ≠ γ) :
    rationalQ γ t =
      t^2+γ*t+γ^2+γ^2*(rationalLambda γ/(t+γ)) := by
  have hd := add_ne_zero_of_ne_charTwo ht
  have h₂ : (2 : K) = 0 := two_zero_rk
  have hlam : γ^2*rationalLambda γ=γ^3+γ := by
    unfold rationalLambda
    field_simp [hγ] <;> ring
  have hz : rationalLambda γ/(t+γ)*(t+γ)=rationalLambda γ := by
    field_simp [hd]
  unfold rationalQ
  apply (div_eq_iff hd).mpr
  calc
    t^3+γ = (t^2+γ*t+γ^2)*(t+γ)+(γ^3+γ) := by
      linear_combination -(γ*t^2+γ^2*t+γ^3)*h₂
    _ = (t^2+γ*t+γ^2)*(t+γ)+γ^2*(rationalLambda γ/(t+γ)*(t+γ)) := by rw [hz,hlam]
    _ = _ := by ring

theorem rationalQ_scaled (γ t : K) (hγ : γ ≠ 0) (ht : t ≠ γ) :
    rationalQ γ t/γ^2=(t/γ)^2+t/γ+1+rationalLambda γ/(t+γ) := by
  rw [rationalQ_division γ t hγ ht]
  field_simp [hγ,add_ne_zero_of_ne_charTwo ht] <;> ring

theorem inverseRationalT_add (γ z : K) :
    inverseRationalT γ z+γ=rationalLambda γ/z := by
  unfold inverseRationalT
  rw [add_comm γ,add_assoc,add_self_charTwo,add_zero]

theorem inverseRationalT_ne (γ z : K) (hlam : rationalLambda γ ≠ 0) (hz : z ≠ 0) :
    inverseRationalT γ z ≠ γ := by
  intro h
  have he := inverseRationalT_add γ z
  rw [h,add_self_charTwo] at he
  exact (div_ne_zero hlam hz) he.symm

theorem reciprocal_substitution_left (γ z : K)
    (hlam : rationalLambda γ ≠ 0) (hz : z ≠ 0) :
    rationalLambda γ/(inverseRationalT γ z+γ)=z := by
  rw [inverseRationalT_add]
  field_simp [hlam,hz]

theorem reciprocal_substitution_right (γ t : K)
    (hlam : rationalLambda γ ≠ 0) (ht : t ≠ γ) :
    inverseRationalT γ (rationalLambda γ/(t+γ))=t := by
  unfold inverseRationalT
  have hd := add_ne_zero_of_ne_charTwo ht
  have he : rationalLambda γ/(rationalLambda γ/(t+γ))=t+γ := by
    field_simp [hlam,hd]
  rw [he,add_comm t γ,← add_assoc,add_self_charTwo,zero_add]

theorem rational_reciprocal_sum (f : K → ℂ) (γ : K)
    (hlam : rationalLambda γ ≠ 0) :
    (∑ t ∈ Finset.univ.filter (fun t : K => t ≠ γ), f t)=
      ∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0), f (inverseRationalT γ z) := by
  classical
  symm
  apply Finset.sum_bij (fun z _ => inverseRationalT γ z)
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      inverseRationalT_ne γ z hlam (Finset.mem_filter.mp hz).2⟩
  · intro z hz z' hz' he
    have h₁ := reciprocal_substitution_left γ z hlam (Finset.mem_filter.mp hz).2
    have h₂ := reciprocal_substitution_left γ z' hlam (Finset.mem_filter.mp hz').2
    rw [he] at h₁
    exact h₁.symm.trans h₂
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    exact ⟨rationalLambda γ/(t+γ),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero hlam (add_ne_zero_of_ne_charTwo ht')⟩,
      reciprocal_substitution_right γ t hlam ht'⟩
  · intros
    rfl

theorem rationalQ_reciprocal_scaled (γ z : K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hz : z ≠ 0) :
    rationalQ γ (inverseRationalT γ z)/γ^2 =
      (rationalA γ/z)^2+rationalA γ/z+1+z := by
  have hlam := rationalLambda_ne_zero γ hγ hγ1
  have ht := inverseRationalT_ne γ z hlam hz
  have hT : inverseRationalT γ z/γ=1+rationalA γ/z := by
    unfold inverseRationalT rationalLambda rationalA
    field_simp [hγ,hz] <;> ring
  rw [rationalQ_scaled γ _ hγ ht,reciprocal_substitution_left γ z hlam hz,
    hT,square_add_charTwo,one_pow]
  linear_combination (two_zero_rk (K:=K))

theorem rationalQ_reciprocal_polynomial (γ z : K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hz : z ≠ 0) :
    rationalQ γ (inverseRationalT γ z)*z^2=γ^2*zPolynomial (rationalA γ) z := by
  calc
    _ = γ^2*((rationalQ γ (inverseRationalT γ z)/γ^2)*z^2) := by
      field_simp [hγ] <;> ring
    _ = _ := by
      rw [rationalQ_reciprocal_scaled γ z hγ hγ1 hz]
      unfold zPolynomial
      field_simp [hz] <;> ring

theorem additive_character_as_one (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (x : K) :
    ψ (x^2+x)=1 := by
  rw [hadd,hsquare,← hadd,add_self_charTwo,hzero]

theorem additive_character_one (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (ω : K) (hω : ω^2+ω+1=0) :
    ψ 1=1 := by
  have he : ω^2+ω=1 := by linear_combination hω-(two_zero_rk (K:=K))
  rw [← he,additive_character_as_one ψ hzero hadd hsquare]

theorem rationalQ_reciprocal_weight (χ ψ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (ω γ z : K)
    (hω : ω^2+ω+1=0) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hz : z ≠ 0) :
    rationalWeight χ ψ γ (rationalQ γ (inverseRationalT γ z)) =
      χ (γ^2)*((1+ψ z)*χ (z*zPolynomial (rationalA γ) z)) := by
  have hphase : ψ (rationalQ γ (inverseRationalT γ z)/γ^2)=ψ z := by
    rw [rationalQ_reciprocal_scaled γ z hγ hγ1 hz,
      hadd ((rationalA γ/z)^2+rationalA γ/z+1) z,
      hadd ((rationalA γ/z)^2+rationalA γ/z) 1,
      additive_character_as_one ψ hzero hadd hsquare,
      additive_character_one ψ hzero hadd hsquare ω hω,one_mul,one_mul]
  have hp := rationalQ_reciprocal_polynomial γ z hγ hγ1 hz
  have he : rationalQ γ (inverseRationalT γ z)*z^3 =
      γ^2*(z*zPolynomial (rationalA γ) z) := by
    linear_combination z*hp
  have hχ := congrArg χ he
  rw [hmul (rationalQ γ (inverseRationalT γ z)) (z^3),hcube z hz,mul_one,
    hmul (γ^2) (z*zPolynomial (rationalA γ) z)] at hχ
  rw [rationalWeight,hphase,hχ]
  ring

end RationalKernel
end ApnRigidity
