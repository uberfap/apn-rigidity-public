import ApnRigidity.PolynomialBoundary
import ApnRigidity.SignedRatio
import ApnRigidity.Gold

open scoped BigOperators Classical

namespace ApnRigidity

section GaussCompletion
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

def scaleEquivGC (a : K) (ha : a ≠ 0) : K ≃ K :=
  { toFun := fun x => a*x
    invFun := fun x => x/a
    left_inv := fun x => by field_simp [ha] <;> ring
    right_inv := fun x => by field_simp [ha] <;> ring }

theorem gaussSum_scaled (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (a : K) :
    (∑ x : K, χ x*ψ (a*x))=(χ a)^2*gaussSumK χ ψ := by
  classical
  by_cases ha : a=0
  · obtain ⟨c,hc,hn⟩ := hχnontrivial
    simp only [ha,zero_mul,hzero,mul_one,hχ0,zero_pow (by decide : 2 ≠ 0)]
    exact multiplicative_sum_zero χ hmul c hc hn
  · calc
      _ = ∑ x : K, χ (x/a)*ψ x := by
        have h := Equiv.sum_comp (scaleEquivGC a ha) (fun x : K => χ (x/a)*ψ x)
        change (∑ x : K, χ ((a*x)/a)*ψ (a*x))=∑ x : K, χ (x/a)*ψ x at h
        have he : ∀ x : K, a*x/a=x := by
          intro x
          field_simp [ha] <;> ring
        simpa only [he] using h
      _ = _ := by
        unfold gaussSumK
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [cubic_character_div χ hχ0 hmul hcube]
        ring

set_option maxHeartbeats 1500000 in
theorem gaussSum_scaled_square (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hsquare : ∀ x, ψ (x^2)=ψ x) (a : K) :
    (∑ x : K, (χ x)^2*ψ (a*x))=χ a*gaussSumK χ ψ := by
  have he : (∑ x : K, (χ x)^2*ψ (a*x))=
      ∑ x : K, χ x*ψ (a^2*x) := by
    let e : K ≃ K := Equiv.ofBijective (fun x => x^2)
      ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
    calc
      _ = ∑ x : K, χ (x^2)*ψ (a^2*x^2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← mul_pow,hsquare,pow_two x,hmul x x,pow_two (χ x)]
      _ = _ := by
        have hs := Equiv.sum_comp e (fun x : K => χ x*ψ (a^2*x))
        change (∑ x : K, χ (x^2)*ψ (a^2*x^2))=∑ x : K, χ x*ψ (a^2*x) at hs
        exact hs
  rw [he,gaussSum_scaled χ ψ hχ0 hmul hcube hχnontrivial hzero]
  by_cases ha : a=0
  · simp [ha,hχ0]
  · have h3 := character_value_cube χ hmul hcube a ha
    rw [pow_two a,hmul a a]
    linear_combination (χ a*gaussSumK χ ψ)*h3

/-- The nonzero-coordinate additive sum, with its exact diagonal. -/
theorem additive_sum_nonzero_scaled (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) (a : K) :
    (∑ y : K, if y=0 then 0 else ψ (a*y))=
      (if a=0 then (Fintype.card K : ℂ) else 0)-1 := by
  classical
  have he : (∑ y : K, if y=0 then 0 else ψ (a*y))=
      ∑ y : K, (ψ (a*y)-(if y=0 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y=0 <;> simp [hy,hzero]
  rw [he,Finset.sum_sub_distrib]
  by_cases ha : a=0
  · simp [ha,hzero]
  · rw [additive_sum_zero_scaled ψ hadd hnontrivial a ha]
    simp [ha]

/-- G times its square-character companion equals the field cardinality.
Frobenius invariance identifies the two companions, giving G²=|K|. -/
theorem gaussSum_square_card (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    (gaussSumK χ ψ)^2=(Fintype.card K : ℂ) := by
  classical
  have hχ1 := cubic_character_one χ hcube
  have hg : gaussSumK (fun x => (χ x)^2) ψ=gaussSumK χ ψ :=
    gaussSum_square_character χ ψ hmul hsquare
  have hprod : (gaussSumK χ ψ)^2=gaussSumK (fun x => (χ x)^2) ψ*gaussSumK χ ψ := by
    rw [hg,pow_two]
  rw [hprod]
  have he : gaussSumK (fun x => (χ x)^2) ψ*gaussSumK χ ψ=
      ∑ y : K, ∑ t : K, if y=0 then 0 else χ t*ψ ((t+1)*y) := by
    unfold gaussSumK
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    change (∑ x : K, (χ y)^2*ψ y*(χ x*ψ x))=_
    by_cases hy : y=0
    · simp [hy,hχ0]
    · calc
        _ = ∑ t : K, (χ y)^2*ψ y*(χ (y*t)*ψ (y*t)) :=
          (Equiv.sum_comp (scaleEquivGC y hy)
            (fun x : K => (χ y)^2*ψ y*(χ x*ψ x))).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          rw [if_neg hy,hmul y t]
          have hp : (t+1)*y=y+y*t := by ring
          rw [hp,hadd]
          calc
            _ = (χ y)^3*(χ t* (ψ y*ψ (y*t))) := by ring
            _ = _ := by rw [character_value_cube χ hmul hcube y hy,one_mul]
  rw [he,Finset.sum_comm]
  have hmain : (∑ t : K, ∑ y : K, if y=0 then 0 else χ t*ψ ((t+1)*y))=
      ∑ t : K, χ t*((if t+1=0 then (Fintype.card K : ℂ) else 0)-1) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [← additive_sum_nonzero_scaled ψ hzero hadd hψnontrivial (t+1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y=0 <;> simp [hy]
  rw [hmain]
  have ht : ∀ t : K, t+1=0 ↔ t=1 := by
    intro t
    constructor
    · intro h
      by_contra hn
      exact add_one_ne_zero_charTwo hn h
    · intro h
      simp [h,add_self_charTwo]
  simp_rw [ht,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib]
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  rw [multiplicative_sum_zero χ hmul c hc hn,sub_zero]
  simp_rw [mul_ite,mul_zero]
  simp [hχ1]

/-- The d=0 case of the Gold sum, obtained from the certified cube filter. -/
theorem gold_zero_linear (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω c : K) (hω : ω^2+ω+1=0) (hc : c ≠ 0) :
    goldW ψ c 0=gaussSumK χ ψ*(χ c+(χ c)^2) := by
  classical
  unfold goldW
  simp only [zero_mul,add_zero]
  have he : (∑ x : K, ψ (c*x^3))=
      ∑ y : K, ((cubeRoots y).card : ℂ)*ψ (c*y) := by
    calc
      _ = ∑ y : K, ∑ _x ∈ Finset.univ.filter (fun x : K => x^3=y), ψ (c*y) :=
        (Finset.sum_fiberwise' Finset.univ (fun x : K => x^3)
          (fun y : K => ψ (c*y))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        change (∑ _x ∈ cubeRoots y, ψ (c*y))=_
        rw [Finset.sum_const,nsmul_eq_mul]
  rw [he]
  simp_rw [cube_root_character_count χ hχ0 hmul hcube hχnontrivial ω _ hω,
    add_mul,one_mul]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    additive_sum_zero_scaled ψ hadd hψnontrivial c hc,zero_add,
    gaussSum_scaled χ ψ hχ0 hmul hcube hχnontrivial hzero c,
    gaussSum_scaled_square χ ψ hχ0 hmul hcube hχnontrivial hzero hsquare c]
  ring

end GaussCompletion
end ApnRigidity
