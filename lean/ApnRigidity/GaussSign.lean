import ApnRigidity.GaussCompletion
import ApnRigidity.Targets

open scoped BigOperators Classical

namespace ApnRigidity

section GaussSign
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- At each nonzero argument the sum of the two cubic characters is
2 on cubes and -1 on the other two classes. -/
theorem cubic_character_pair_indicator (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) (x : K) :
    χ x+(χ x)^2=
      (if χ x=1 then 3 else 0)-(if x=0 then 0 else 1) := by
  classical
  by_cases hx : x=0
  · simp [hx,hχ0]
  · have h3 := character_value_cube χ hmul hcube x hx
    by_cases h : χ x=1
    · norm_num [h,hx]
    · have hp : (χ x-1)*(χ x+(χ x)^2+1)=0 := by
        linear_combination h3
      have hz := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h)
      simp only [if_neg h,if_neg hx]
      linear_combination hz

/-- The signed weight of the cube class is an actual integer. -/
noncomputable def gaussCubeWeight (χ ψ : K → ℂ) : ℤ :=
  ∑ x : K, if χ x=1 then (if ψ x=1 then (1 : ℤ) else -1) else 0

theorem gaussCubeWeight_cast (χ ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    (gaussCubeWeight χ ψ : ℂ)=∑ x : K, if χ x=1 then ψ x else 0 := by
  classical
  unfold gaussCubeWeight
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : χ x=1
  · rw [if_pos h,if_pos h]
    rcases binary_character_values ψ hzero hadd x with hp | hp
    · norm_num [hp]
    · norm_num [hp]
  · simp [h]

/-- Twice G is congruent to 1 modulo 3, in the precise form of an
integer-weight identity. This uses the squaring permutation and
additive orthogonality, not a lifting theorem for Gauss sums. -/
theorem gaussSum_integer_congruence (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    2*gaussSumK χ ψ=3*(gaussCubeWeight χ ψ : ℂ)+1 := by
  classical
  have he : 2*gaussSumK χ ψ=
      ∑ x : K, (χ x+(χ x)^2)*ψ x := by
    have hg := gaussSum_square_character χ ψ hmul hsquare
    have hh : gaussSumK χ ψ+gaussSumK (fun x => (χ x)^2) ψ=
        ∑ x : K, (χ x+(χ x)^2)*ψ x := by
      unfold gaussSumK
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hg] at hh
    linear_combination hh
  rw [he,gaussCubeWeight_cast χ ψ hzero hadd]
  simp_rw [cubic_character_pair_indicator χ hχ0 hmul hcube,sub_mul]
  rw [Finset.sum_sub_distrib]
  have hmain : (∑ x : K, (if χ x=1 then (3 : ℂ) else 0)*ψ x)=
      3*(∑ x : K, if χ x=1 then ψ x else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : χ x=1 <;> simp [h]
  have hrest : (∑ x : K, (if x=0 then (0 : ℂ) else 1)*ψ x)= -1 := by
    have h := additive_sum_nonzero_scaled ψ hzero hadd hψnontrivial 1
    have hh : (∑ x : K, (if x=0 then (0 : ℂ) else 1)*ψ x)=
        ∑ x : K, if x=0 then 0 else ψ (1*x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x=0 <;> simp [hx]
    rw [hh,h]
    simp
  rw [hmain,hrest]
  ring

/-- Every power of -2 is congruent to 1 modulo 3. -/
theorem negTwo_pow_mod_three (j : ℕ) :
    ∃ k : ℤ, (-2 : ℤ)^j=1+3*k := by
  induction j with
  | zero => exact ⟨0,by norm_num⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨-1-2*k,?_⟩
    rw [pow_succ,hk]
    ring

/-- The numerical sign of the cubic Gauss sum over a field of order
4^j. The proof is elementary: square value and integer congruence. -/
theorem gaussSum_sign (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (j : ℕ) (hcard : Fintype.card K=4^j) :
    gaussSumK χ ψ=gaussSign j := by
  let G := gaussSumK χ ψ
  let P : ℂ := (-2 : ℂ)^j
  have hg : G^2=(Fintype.card K : ℂ) :=
    gaussSum_square_card χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
      hψnontrivial
  have hp : P^2=(Fintype.card K : ℂ) := by
    dsimp [P]
    rw [hcard,Nat.cast_pow,← pow_mul,Nat.mul_comm j 2,pow_mul]
    norm_num
  have hf : (G-P)*(G+P)=0 := by linear_combination hg-hp
  rcases mul_eq_zero.mp hf with h | h
  · have hGP : G=P := sub_eq_zero.mp h
    have hc := gaussSum_integer_congruence χ ψ hχ0 hmul hcube hzero hadd hsquare
      hψnontrivial
    change 2*G=3*(gaussCubeWeight χ ψ : ℂ)+1 at hc
    rw [hGP] at hc
    have hi : 2*((-2 : ℤ)^j)=3*gaussCubeWeight χ ψ+1 := by
      dsimp [P] at hc
      exact_mod_cast hc
    obtain ⟨k,hk⟩ := negTwo_pow_mod_three j
    rw [hk] at hi
    omega
  · change G= -P
    linear_combination h

end GaussSign
end ApnRigidity
