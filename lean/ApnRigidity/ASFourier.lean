import ApnRigidity.GaussCompletion
import ApnRigidity.OrdinaryCorrelation

open scoped BigOperators Classical

namespace ApnRigidity

section ASFourier
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- On a rational Artin–Schreier frequency, the linear additive phase
becomes a scaled Artin–Schreier phase. -/
theorem as_fourier_phase (ψ : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (b y : K) :
    ψ ((b^2+b)*y)=ψ (b^2*(y^2+y)) := by
  have he : (b^2+b)*y=b^2*y+b*y := by ring
  have hf : b^2*(y^2+y)=(b*y)^2+b^2*y := by ring
  rw [he,hf,hadd (b^2*y) (b*y),hadd ((b*y)^2) (b^2*y),hsquare (b*y)]
  ring

set_option maxHeartbeats 1500000 in
/-- Equation (1) of §84: the Fourier transform of the squared
Artin–Schreier character is the character-weighted rational root count.
Both the empty and split fibres are proved, including t=0. -/
theorem as_character_fourier (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (t : K) :
    (∑ y : K, (χ (y*(y+1)))^2*ψ (t*y))=
      gaussSumK χ ψ*(∑ b ∈ quadraticRoots 1 t, (χ b)^2) := by
  classical
  by_cases ht : ∃ b : K, b^2+b=t
  · obtain ⟨b,hb⟩ := ht
    have hr : b^2+1*b=t := by simpa only [one_mul] using hb
    have hne : b ≠ b+1 := by
      intro h
      have hh : (1 : K)=0 := by linear_combination -h
      exact one_ne_zero hh
    have hroot :
        (∑ a ∈ quadraticRoots 1 t, (χ a)^2)=(χ b)^2+(χ (b+1))^2 := by
      have hn : b ∉ ({b+1} : Finset K) := by simpa using hne
      rw [quadraticRoots_eq_pair 1 t b hr,Finset.sum_insert hn,Finset.sum_singleton]
    have he : (∑ y : K, (χ (y*(y+1)))^2*ψ (t*y))=
        ∑ y : K, (χ (y^2+y))^2*ψ (b^2*(y^2+y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← hb,as_fourier_phase ψ hadd hsquare b y,
        show y*(y+1)=y^2+y by ring]
    rw [he,← artinSchreier_sum ψ hzero hadd hsquare hψnontrivial
      (fun z => (χ z)^2*ψ (b^2*z)),hroot]
    have hexpand :
        (∑ z : K, (1+ψ z)*((χ z)^2*ψ (b^2*z)))=
          ∑ z : K, ((χ z)^2*ψ (b^2*z)+(χ z)^2*ψ ((b+1)^2*z)) := by
      apply Finset.sum_congr rfl
      intro z _
      have hf : (b+1)^2*z=z+b^2*z := by
        rw [square_add_charTwo,one_pow]
        ring
      rw [hf,hadd z (b^2*z)]
      ring
    rw [hexpand,Finset.sum_add_distrib,
      gaussSum_scaled_square χ ψ hχ0 hmul hcube hχnontrivial hzero hsquare (b^2),
      gaussSum_scaled_square χ ψ hχ0 hmul hcube hχnontrivial hzero hsquare ((b+1)^2),
      pow_two b,hmul b b,pow_two (b+1),hmul (b+1) (b+1)]
    ring
  · have hnot : ψ t ≠ 1 := fun h =>
      ht ((artinSchreier_iff_character_one ψ hzero hadd hsquare hψnontrivial t).mpr h)
    have hneg : ψ t= -1 := (binary_character_values ψ hzero hadd t).resolve_left hnot
    have hroot : quadraticRoots (1 : K) t=∅ := by
      ext b
      simp only [mem_quadraticRoots,one_mul,Finset.notMem_empty,iff_false]
      exact fun hb => ht ⟨b,hb⟩
    rw [hroot,Finset.sum_empty,mul_zero]
    let F : K → ℂ := fun y => (χ (y*(y+1)))^2*ψ (t*y)
    have hperm := Equiv.sum_comp (translationEquivOC 1) F
    change (∑ y : K, F (y+1))=∑ y : K, F y at hperm
    have hterm : ∀ y : K, F (y+1)= -F y := by
      intro y
      unfold F
      rw [add_assoc y 1 1,add_self_charTwo,add_zero,mul_comm (y+1) y,
        mul_add t y 1,mul_one,hadd (t*y) t,hneg]
      ring
    simp_rw [hterm] at hperm
    rw [Finset.sum_neg_distrib] at hperm
    change (∑ y : K, F y)=0
    linear_combination -hperm/2

end ASFourier
end ApnRigidity
