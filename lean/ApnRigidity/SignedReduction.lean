import ApnRigidity.CorrelationAssembly
import ApnRigidity.GaussCompletion

open scoped BigOperators Classical

namespace ApnRigidity

section SignedReduction
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_sr : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

noncomputable def signedSlice (χ ψ : K → ℂ) (x y : K) : ℂ :=
  ∑ B : K, χ B*χ (y*(y+1))*(χ (1+y*x^3+y*B*(x+1)))^2*ψ B

/-- The diagonal x=1 contributes exactly minus the actual Gauss sum. -/
theorem signedSlice_one (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1) :
    (∑ y : K, signedSlice χ ψ 1 y)= -gaussSumK χ ψ := by
  classical
  have he : ∀ y : K, signedSlice χ ψ 1 y=
      gaussSumK χ ψ*χ (y*(y+1)/(1+y)) := by
    intro y
    unfold signedSlice gaussSumK
    simp only [one_pow,mul_one,add_self_charTwo,mul_zero,add_zero]
    rw [Finset.sum_mul,cubic_character_div χ hχ0 hmul hcube]
    apply Finset.sum_congr rfl
    intro B _
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hf : (∑ y : K, χ (y*(y+1)/(1+y)))=completedF χ 1 := by
    unfold completedF
    simp only [one_mul]
  rw [hf,completedF_one χ hχ0 hmul hcube hχnontrivial]
  ring

/-- The off-diagonal phase after x=t+1 and y=1/(1+v). -/
theorem signed_phase_div (t v : K) (ht : t ≠ 0) (hv : v ≠ 1) :
    (1+(1/(1+v))*(t+1)^3)/((1/(1+v))*t)=
      t^2+t+1+v/t := by
  have hd : 1+v ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hv
  have h₂ : (2 : K)=0 := two_zero_sr
  field_simp [hd,ht]
  linear_combination (t^2+t+1)*h₂

theorem signed_y_translate (v : K) (hv : v ≠ 1) :
    1/(1+v)+1=v/(1+v) := by
  have hd : 1+v ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hv
  field_simp [hd]
  linear_combination (two_zero_sr (K:=K))

/-- The full inner B sum at x=t+1, in the coordinates of §84(11). -/
theorem signedSlice_reduced (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t ≠ 1) (t v : K)
    (ht : t ≠ 0) :
    signedSlice χ ψ (t+1) (1/(1+v))=
      (χ t)^2*χ (v/(1+v))*
        (∑ k : K, χ (k/(1+k))*ψ (k*(t^2+t+1+v/t))) := by
  classical
  by_cases hv : v=1
  · simp [hv,signedSlice,add_self_charTwo,hχ0]
  · let y : K := 1/(1+v)
    have hd : 1+v ≠ 0 := by
      simpa only [add_comm] using add_one_ne_zero_charTwo hv
    have hy : y ≠ 0 := div_ne_zero one_ne_zero hd
    have hyt : y*t ≠ 0 := mul_ne_zero hy ht
    let a : K := t^2+t+1+v/t
    have hphase : (1+y*(t+1)^3)/(y*t)=a :=
      signed_phase_div t v ht hv
    have ha : 1+y*(t+1)^3=(y*t)*a := by
      simpa only [mul_comm a (y*t)] using (div_eq_iff hyt).mp hphase
    have hcoef : χ (y*(y+1))*(χ (y*t))^2=
        (χ t)^2*χ (v/(1+v)) := by
      have hy1 : y+1=v/(1+v) := signed_y_translate v hv
      rw [hmul y (y+1),hmul y t,hy1]
      calc
        _ = (χ y)^3*((χ t)^2*χ (v/(1+v))) := by ring
        _ = _ := by rw [character_value_cube χ hmul hcube y hy,one_mul]
    change signedSlice χ ψ (t+1) y=_
    unfold signedSlice
    have he : (∑ B : K,
        χ B*χ (y*(y+1))*(χ (1+y*(t+1)^3+y*B*(t+1+1)))^2*ψ B)=
        ∑ B : K, (χ (y*(y+1))*(χ (y*t))^2)*
          (χ B*(χ (B+a))^2*ψ B) := by
      apply Finset.sum_congr rfl
      intro B _
      have h : 1+y*(t+1)^3+y*B*(t+1+1)=(y*t)*(B+a) := by
        rw [add_assoc t 1 1,add_self_charTwo,add_zero,ha]
        ring
      rw [h,hmul (y*t) (B+a)]
      ring
    rw [he,← Finset.mul_sum,hcoef,
      signed_ratio_sum χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hψnontrivial a]

noncomputable def signedPhaseSum (χ ψ : K → ℂ) : ℂ :=
  ∑ t ∈ Finset.univ.filter (fun t : K => t ≠ 0), ∑ v : K,
    (χ t)^2*χ (v/(1+v))*
      (∑ k : K, χ (k/(1+k))*ψ (k*(t^2+t+1+v/t)))

/-- Full reduction (11), including the exact x=1 correction. The v
and k sums are unrestricted because their excluded weights are zero. -/
theorem signedU_phase_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t ≠ 1) :
    signedU χ ψ+gaussSumK χ ψ=signedPhaseSum χ ψ := by
  classical
  have he : signedU χ ψ=∑ t : K, ∑ y : K, signedSlice χ ψ (t+1) y :=
    (Equiv.sum_comp (translationEquivOC 1)
      (fun x : K => ∑ y : K, signedSlice χ ψ x y)).symm
  rw [he]
  have hpart := Finset.sum_erase_add (Finset.univ : Finset K)
    (fun t => ∑ y : K, signedSlice χ ψ (t+1) y) (Finset.mem_univ (0 : K))
  simp only [zero_add,signedSlice_one χ ψ hχ0 hmul hcube hχnontrivial] at hpart
  rw [← hpart]
  have hfilter : (Finset.univ : Finset K).erase 0=
      Finset.univ.filter (fun t : K => t ≠ 0) := by
    ext t
    simp
  rw [hfilter]
  have hcancel : ∀ a : ℂ, a + -gaussSumK χ ψ+gaussSumK χ ψ=a := by
    intro a
    ring
  rw [hcancel]
  unfold signedPhaseSum
  apply Finset.sum_congr rfl
  intro t ht
  have ht0 := (Finset.mem_filter.mp ht).2
  calc
    _ = ∑ v : K, signedSlice χ ψ (t+1) (1/(1+v)) := by
      calc
        _ = ∑ v : K, signedSlice χ ψ (t+1) (1/v) :=
          (Equiv.sum_comp (reciprocalEquiv 1 (one_ne_zero : (1 : K) ≠ 0))
            (fun y : K => signedSlice χ ψ (t+1) y)).symm
        _ = ∑ v : K, signedSlice χ ψ (t+1) (1/(v+1)) :=
          (Equiv.sum_comp (translationEquivOC 1)
            (fun v : K => signedSlice χ ψ (t+1) (1/v))).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro v _
          rw [add_comm v 1]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      exact signedSlice_reduced χ ψ hχ0 hmul hcube hχnontrivial
        hzero hadd hψnontrivial t v ht0

end SignedReduction
end ApnRigidity
