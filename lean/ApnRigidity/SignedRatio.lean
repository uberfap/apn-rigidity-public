import ApnRigidity.GoldKloosterman

open scoped BigOperators Classical

namespace ApnRigidity

section SignedRatio
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Character of a ratio, including zero denominator with zero extension. -/
theorem cubic_character_div (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (a b : K) :
    χ (a/b)=χ a*(χ b)^2 := by
  by_cases hb : b=0
  · simp [hb,hχ0]
  · have hprod : χ (a/b)*χ b=χ a := by
      rw [← hmul,div_mul_cancel₀ _ hb]
    have h3 := character_value_cube χ hmul hcube b hb
    linear_combination (χ b)^2*hprod-χ (a/b)*h3

noncomputable def ratioInvolution (t : K) : K :=
  if t=1 then 1 else t/(1+t)

theorem ratioInvolution_sq (t : K) :
    ratioInvolution (ratioInvolution t)=t := by
  classical
  by_cases ht : t=1
  · simp [ratioInvolution,ht]
  · have hd : 1+t ≠ 0 := by
      simpa only [add_comm] using add_one_ne_zero_charTwo ht
    have hnot : t/(1+t) ≠ 1 := by
      intro h
      have hh := (div_eq_iff hd).mp h
      have hz : (1 : K)=0 := by linear_combination -hh
      exact one_ne_zero hz
    have hden : 1+t/(1+t)=1/(1+t) := by
      have h₂ : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
      field_simp [hd]
      linear_combination t*h₂
    simp only [ratioInvolution,if_neg ht,if_neg hnot]
    rw [hden]
    field_simp [hd]

noncomputable def ratioEquiv : K ≃ K :=
  { toFun := ratioInvolution
    invFun := ratioInvolution
    left_inv := ratioInvolution_sq
    right_inv := ratioInvolution_sq }

/-- The Möbius map t/(1+t) permutes K with the point 1 removed.
At 1 its zero-extended weight is zero instead of chi(1)=1. -/
theorem ratio_character_sum (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1) :
    (∑ t : K, χ (t/(1+t)))=-1 := by
  classical
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have hχ1 : χ 1=1 := by simpa using hcube 1 one_ne_zero
  have he : (∑ t : K, χ (t/(1+t)))=
      ∑ t : K, (χ (ratioInvolution t)-(if t=1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t=1
    · simp [ht,ratioInvolution,add_self_charTwo,hχ0,hχ1]
    · simp [ratioInvolution,ht]
  rw [he,Finset.sum_sub_distrib]
  have ho : (∑ t : K, χ (ratioInvolution t))=0 :=
    (Equiv.sum_comp (ratioEquiv : K ≃ K) χ).trans
      (multiplicative_sum_zero χ hmul c hc hn)
  rw [ho]
  simp

/-- The nonzero-a Fourier identity is just the scaling B=a*k.
For a=0, both sides equal -1 by additive and multiplicative
orthogonality. No Gauss-sum evaluation or inversion is required. -/
theorem signed_ratio_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t ≠ 1) (a : K) :
    (∑ B : K, χ B*(χ (B+a))^2*ψ B)=
      ∑ k : K, χ (k/(1+k))*ψ (k*a) := by
  classical
  by_cases ha : a=0
  · subst a
    have he : (∑ B : K, χ B*(χ (B+0))^2*ψ B)=
        ∑ B : K, (ψ B-(if B=0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : B=0
      · simp [hB,hχ0,hzero]
      · rw [if_neg hB,add_zero,sub_zero]
        calc
          _ = (χ B)^3*ψ B := by ring
          _ = _ := by rw [character_value_cube χ hmul hcube B hB,one_mul]
    rw [he,Finset.sum_sub_distrib]
    have ho : (∑ B : K, ψ B)=0 := by
      simpa only [one_mul] using additive_sum_zero_scaled ψ hadd hψnontrivial 1
        (one_ne_zero : (1 : K) ≠ 0)
    rw [ho]
    simp only [mul_zero,hzero,mul_one]
    rw [ratio_character_sum χ hχ0 hmul hcube hχnontrivial]
    simp
  · let e : K ≃ K :=
      { toFun := fun k => a*k
        invFun := fun B => B/a
        left_inv := fun k => by field_simp [ha] <;> ring
        right_inv := fun B => by field_simp [ha] <;> ring }
    calc
      _ = ∑ k : K, χ (a*k)*(χ (a*k+a))^2*ψ (a*k) :=
        (Equiv.sum_comp e (fun B : K => χ B*(χ (B+a))^2*ψ B)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        have hh : a*k+a=a*(1+k) := by ring
        rw [hh,hmul a k,hmul a (1+k),cubic_character_div χ hχ0 hmul hcube,
          mul_comm k a]
        calc
          _ = (χ a)^3*(χ k*(χ (1+k))^2*ψ (a*k)) := by ring
          _ = _ := by rw [character_value_cube χ hmul hcube a ha,one_mul]

end SignedRatio
end ApnRigidity
