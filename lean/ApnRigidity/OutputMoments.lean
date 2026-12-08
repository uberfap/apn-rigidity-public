import ApnRigidity.WalshMask

open scoped BigOperators Classical

namespace ApnRigidity

section OutputMoments
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

theorem dobbertin_ne_zero_of_parameter (j : ℕ) (x : L) (hx : x≠0) :
    dobbertin (4^j) x≠0 := by
  unfold dobbertin
  exact pow_ne_zero _ hx

/-- All nonzero outputs are cubes, directly from the certified gcd. -/
theorem dobbertin_character_one (χ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hcube : ∀ a : L, a≠0 → χ (a^3)=1)
    (x : L) (hx : x≠0) :
    χ (dobbertin (4^j) x)=1 := by
  have hd := Nat.gcd_dvd_left (dobbertinExponent (4^j)) ((4^j)^5-1)
  rw [dobbertinExponent_gcd j hj] at hd
  obtain ⟨k,hk⟩ := hd
  unfold dobbertin
  rw [hk,Nat.mul_comm 3 k,pow_mul]
  exact hcube _ (pow_ne_zero _ hx)

theorem outputWalsh_first (ψ : L → ℂ) (j : ℕ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t≠1) :
    (∑ a : L, outputWalsh ψ (4^j) a)=(Fintype.card L : ℂ) := by
  classical
  unfold outputWalsh
  rw [Finset.sum_comm]
  have he : (∑ x : L, ∑ a : L, ψ (x+a*dobbertin (4^j) x))=
      ∑ x : L, if x=0 then (Fintype.card L : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [hadd x]
    rw [← Finset.mul_sum,additive_sum_diagonal ψ hzero hadd hnontrivial]
    by_cases hx : x=0
    · simp [hx,dobbertin_zero_of_parameter,hzero]
    · simp [hx,dobbertin_ne_zero_of_parameter j x hx]
  rw [he]
  simp

/-- The nontrivial cubic twist of the first output Walsh moment
is -G_L. The zero output has zero cubic-character weight. -/
theorem outputWalsh_twisted_first (χ ψ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t≠1) :
    (∑ a : L, χ a*outputWalsh ψ (4^j) a)= -gaussSumK χ ψ := by
  classical
  unfold outputWalsh
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he : (∑ x : L, ∑ a : L, χ a*ψ (x+a*dobbertin (4^j) x))=
      ∑ x : L, ψ x*((χ (dobbertin (4^j) x))^2*gaussSumK χ ψ) := by
    apply Finset.sum_congr rfl
    intro x _
    calc
      _=ψ x*(∑ a : L, χ a*ψ (dobbertin (4^j) x*a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hadd x,mul_comm a (dobbertin (4^j) x)]
        ring
      _=_ := by rw [gaussSum_scaled χ ψ hχ0 hmul hcube hnontrivial hzero]
  rw [he]
  have hterm : ∀ x : L, ψ x*((χ (dobbertin (4^j) x))^2*gaussSumK χ ψ)=
      if x=0 then 0 else ψ x*gaussSumK χ ψ := by
    intro x
    by_cases hx : x=0
    · simp [hx,dobbertin_zero_of_parameter,hχ0]
    · simp [hx,dobbertin_character_one χ j hj hcard hcube x hx]
  simp_rw [hterm]
  have he' : (∑ x : L, if x=0 then 0 else ψ x*gaussSumK χ ψ)=
      ∑ x ∈ Finset.univ.filter (fun x : L => x≠0), ψ x*gaussSumK χ ψ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x=0 <;> simp [hx]
  rw [he']
  rw [← Finset.sum_mul,nonzero_sum_complete ψ]
  have hsum : (∑ x : L, ψ x)=0 := by
    simpa only [one_mul] using additive_sum_zero_scaled ψ hadd hψnontrivial 1 one_ne_zero
  rw [hsum,hzero]
  ring

/-- Frobenius fixes the actual output Walsh value at squared masks. -/
theorem outputWalsh_square_mask (ψ : L → ℂ) (s : ℕ)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (a : L) :
    outputWalsh ψ s (a^2)=outputWalsh ψ s a := by
  classical
  let e : L ≃ L := Equiv.ofBijective (fun x : L => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  unfold outputWalsh
  calc
    _ = ∑ x : L, ψ (x^2+a^2*dobbertin s (x^2)) := by
      have h := Equiv.sum_comp e (fun x : L => ψ (x+a^2*dobbertin s x))
      change (∑ x : L, ψ (x^2+a^2*dobbertin s (x^2)))=_
        at h
      exact h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      have hp : dobbertin s (x^2)=(dobbertin s x)^2 := by
        unfold dobbertin
        rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (dobbertinExponent s)]
      rw [hp,← mul_pow,← square_add_charTwo,hsquare]

/-- Every test function of a Walsh value has equal two cubic twists. -/
theorem outputWalsh_twists_equal (χ ψ : L → ℂ) (s : ℕ) (f : ℂ → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) :
    (∑ a : L, (χ a)^2*f (outputWalsh ψ s a))=
      ∑ a : L, χ a*f (outputWalsh ψ s a) := by
  classical
  let e : L ≃ L := Equiv.ofBijective (fun x : L => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  calc
    _ = ∑ a : L, χ (a^2)*f (outputWalsh ψ s (a^2)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [outputWalsh_square_mask ψ s hsquare,pow_two a,hmul,pow_two (χ a)]
    _ = _ := by
      have he := Equiv.sum_comp e (fun a : L => χ a*f (outputWalsh ψ s a))
      change (∑ a : L, χ (a^2)*f (outputWalsh ψ s (a^2)))=_ at he
      exact he

/-- The two original Walsh orientations meet in this exact identity.
Only the standard APN hypothesis and character laws occur; the
signed Walsh spectrum is not needed for this step. -/
theorem axisTrace_output_discrepancy (χ ψ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    2*(Fintype.card L : ℂ)*gaussSumK χ ψ*
      (axisTrace (4^j) χ-gaussSumK χ ψ)=
      (∑ a : L, walshCubicDiscrepancy (Fintype.card L : ℂ)
        (outputWalsh ψ (4^j) a))+
      2*(∑ a : L, χ a*walshCubicDiscrepancy (Fintype.card L : ℂ)
        (outputWalsh ψ (4^j) a)) := by
  classical
  have ha := axisWalsh_discrepancy_of_APN χ ψ j hj hcard hAPN hχ0 hmul hcube
    hnontrivial hzero hadd hsquare hψnontrivial ω hω
  have hf := axisWalsh_discrepancy_mask_filter χ ψ j hj hcard hχ0 hmul hcube
    hnontrivial hzero hadd hsquare hψnontrivial ω hω
  change (∑ v : L, walshCubicDiscrepancy (Fintype.card L : ℂ)
    (axisWalsh ψ (4^j) v))=_ at ha
  rw [hf] at ha
  simp_rw [add_mul,one_mul,Finset.sum_add_distrib] at ha
  rw [outputWalsh_twists_equal χ ψ (4^j)
    (walshCubicDiscrepancy (Fintype.card L : ℂ)) hmul hsquare] at ha
  linear_combination -ha

end OutputMoments
end ApnRigidity
