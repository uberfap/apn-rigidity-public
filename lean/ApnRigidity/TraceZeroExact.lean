import ApnRigidity.FixedFieldTransport
import ApnRigidity.KernelMellin

open scoped BigOperators Classical

namespace ApnRigidity

section WeightedGoldZero
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem gold_zero_weighted_first (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ t : K, t ≠ 0 ∧ χ t ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ b ∈ Finset.univ.filter (fun x : K => x≠0),
      χ (1/b)*goldW ψ b 0)=((Fintype.card K : ℂ)-1)*gaussSumK χ ψ := by
  classical
  let S : Finset K := Finset.univ.filter (fun x : K => x≠0)
  let G := gaussSumK χ ψ
  have he : (∑ b ∈ S, χ (1/b)*goldW ψ b 0)=
      ∑ b ∈ S, G*(1+χ b) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 := (Finset.mem_filter.mp hb).2
    have h3 := character_value_cube χ hmul hcube b hb0
    rw [gold_zero_linear χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
      hψnontrivial ω b hω hb0,cubic_character_div χ hχ0 hmul hcube,
      cubic_character_one χ hcube,one_mul]
    change (χ b)^2*(G*(χ b+(χ b)^2))=G*(1+χ b)
    linear_combination G*(1+χ b)*h3
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have hsum : (∑ b ∈ S, χ b)=0 := by
    unfold S
    rw [nonzero_sum_complete,multiplicative_sum_zero χ hmul c hc hn,hχ0,sub_zero]
  have hcard : (S.card : ℂ)=(Fintype.card K : ℂ)-1 := by
    have hset : S=(Finset.univ : Finset K).erase 0 := by ext x; simp [S]
    rw [hset]
    have h := Finset.card_erase_add_one (Finset.mem_univ (0 : K))
    rw [Finset.card_univ] at h
    have h' := congrArg (fun n : ℕ => (n : ℂ)) h
    push_cast at h'
    linear_combination h'
  rw [he,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,hsum,add_zero,
    nsmul_eq_mul,mul_one,hcard]
  ring

theorem gold_zero_unweighted_first (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ t : K, t ≠ 0 ∧ χ t ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ b ∈ Finset.univ.filter (fun x : K => x≠0), goldW ψ b 0)=0 := by
  classical
  let S : Finset K := Finset.univ.filter (fun x : K => x≠0)
  have he : (∑ b ∈ S, goldW ψ b 0)=
      ∑ b ∈ S, gaussSumK χ ψ*(χ b+(χ b)^2) := by
    apply Finset.sum_congr rfl
    intro b hb
    exact gold_zero_linear χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
      hψnontrivial ω b hω (Finset.mem_filter.mp hb).2
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  rw [he,← Finset.mul_sum,Finset.sum_add_distrib]
  unfold S
  rw [nonzero_sum_complete χ,multiplicative_sum_zero χ hmul c hc hn,
    nonzero_sum_complete (fun x => (χ x)^2),
    cubic_character_square_sum_zero χ hmul hcube c hc hn]
  simp [hχ0]

end WeightedGoldZero

section TraceZeroExact
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- The nontrivial cubic twist of the trace-zero first moment is
exactly (s^2-1)G. The character is evaluated at the actual norm;
only its restriction to the embedded base field must be nontrivial. -/
theorem traceZeroWalsh_cubic_first (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ t : K, t ≠ 0 ∧ χ (i t) ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ a ∈ (traceZeroNonzero j : Finset L),
      χ (quinticN (4^j) a)*traceZeroWalsh ψ j a)=
      (((4 : ℂ)^j)^2-1)*gaussSign j := by
  classical
  let χK : K → ℂ := fun t => χ (i t)
  let ψK : K → ℂ := fun t => ψ (i t)
  have hχ0K : χK 0=0 := by simp [χK,hχ0]
  have hmulK : ∀ a b, χK (a*b)=χK a*χK b := by
    intro a b
    simp [χK,map_mul,hmul]
  have hcubeK : ∀ a : K, a≠0 → χK (a^3)=1 := by
    intro a ha
    dsimp [χK]
    rw [map_pow]
    exact hcube _ ((map_ne_zero i).mpr ha)
  have hzeroK : ψK 0=1 := by simp [ψK,hzero]
  have haddK : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  have hsquareK : ∀ a, ψK (a^2)=ψK a := by
    intro a
    simp [ψK,map_pow,hsquare]
  have hnK : ∃ t, ψK t ≠ 1 :=
    quintic_restriction_nontrivial i ψ j hj hK hcard hzero hadd hsquare hψnontrivial
  have hν : ∀ t a : L, t ≠ 0 → χ (t^3*a)=χ a := by
    intro t a ht
    rw [hmul,hcube t ht,one_mul]
  have he := traceZeroWalsh_weighted_base i ψ χ j hj hK hcard hν
    hzero hadd hsquare hψnontrivial
  change _=(((4 : ℂ)^j)^2-1)*
    (∑ b ∈ Finset.univ.filter (fun x : K => x≠0),
      χK (1/b)*goldW ψK b 0) at he
  rw [gold_zero_weighted_first χK ψK hχ0K hmulK hcubeK hχnontrivial
    hzeroK haddK hsquareK hnK ω hω,
    gaussSum_sign χK ψK hχ0K hmulK hcubeK hχnontrivial hzeroK haddK
      hsquareK hnK j hK,hK,Nat.cast_pow] at he
  norm_num at he
  have hs : (4 : ℂ)^j-1 ≠ 0 := by
    have hp : (1 : ℕ)<4^j := Nat.one_lt_pow hj (by decide)
    intro h
    have h' : (4 : ℂ)^j=1 := sub_eq_zero.mp h
    have h'' : (4 : ℕ)^j=1 := by exact_mod_cast h'
    omega
  apply mul_left_cancel₀ hs
  linear_combination he

/-- The unweighted trace-zero first moment is zero. -/
theorem traceZeroWalsh_untwisted_first (i : K →+* L) (χ ψ : L → ℂ) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ t : K, t ≠ 0 ∧ χ (i t) ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    (∑ a ∈ (traceZeroNonzero j : Finset L), traceZeroWalsh ψ j a)=0 := by
  classical
  let χK : K → ℂ := fun t => χ (i t)
  let ψK : K → ℂ := fun t => ψ (i t)
  have hχ0K : χK 0=0 := by simp [χK,hχ0]
  have hmulK : ∀ a b, χK (a*b)=χK a*χK b := by
    intro a b
    simp [χK,map_mul,hmul]
  have hcubeK : ∀ a : K, a≠0 → χK (a^3)=1 := by
    intro a ha
    dsimp [χK]
    rw [map_pow]
    exact hcube _ ((map_ne_zero i).mpr ha)
  have hzeroK : ψK 0=1 := by simp [ψK,hzero]
  have haddK : ∀ a b, ψK (a+b)=ψK a*ψK b := by
    intro a b
    simp [ψK,map_add,hadd]
  have hsquareK : ∀ a, ψK (a^2)=ψK a := by
    intro a
    simp [ψK,map_pow,hsquare]
  have hnK : ∃ t, ψK t ≠ 1 :=
    quintic_restriction_nontrivial i ψ j hj hK hcard hzero hadd hsquare hψnontrivial
  have he := traceZeroWalsh_weighted_base i ψ (fun _ => 1) j hj hK hcard
    (by intros; rfl) hzero hadd hsquare hψnontrivial
  simp only [one_mul] at he
  change _=(((4 : ℂ)^j)^2-1)*
    (∑ b ∈ Finset.univ.filter (fun x : K => x≠0), goldW ψK b 0) at he
  rw [gold_zero_unweighted_first χK ψK hχ0K hmulK hcubeK hχnontrivial
    hzeroK haddK hsquareK hnK ω hω,mul_zero] at he
  have hs : (4 : ℂ)^j-1 ≠ 0 := by
    have hp : (1 : ℕ)<4^j := Nat.one_lt_pow hj (by decide)
    intro h
    have h' : (4 : ℂ)^j=1 := sub_eq_zero.mp h
    have h'' : (4 : ℕ)^j=1 := by exact_mod_cast h'
    omega
  exact (mul_eq_zero.mp he).resolve_left hs

end TraceZeroExact
end ApnRigidity
