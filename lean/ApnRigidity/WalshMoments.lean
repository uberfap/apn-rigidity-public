import ApnRigidity.GaussSign
import ApnRigidity.RationalKernel

open scoped BigOperators Classical

namespace ApnRigidity

section WalshMoments
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- Walsh sum with variable input mask and fixed output mask one. -/
noncomputable def axisWalsh (ψ : L → ℂ) (s : ℕ) (v : L) : ℂ :=
  ∑ x : L, ψ (v*x+dobbertin s x)

noncomputable def axisTriple (ψ : L → ℂ) (s : ℕ) : ℂ :=
  ∑ x : L, ∑ y : L, ψ (dobbertin s x+dobbertin s y+dobbertin s (x+y))

def axisDelta (s : ℕ) (u : L) : L :=
  1+dobbertin s u+dobbertin s (u+1)

theorem additive_sum_diagonal (ψ : L → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) (a : L) :
    (∑ v : L, ψ (v*a))=if a=0 then (Fintype.card L : ℂ) else 0 := by
  classical
  by_cases ha : a=0
  · simp [ha,hzero]
  · rw [if_neg ha]
    simpa only [mul_comm] using additive_sum_zero_scaled ψ hadd hnontrivial a ha

theorem cube_sum_expansion (f : L → ℂ) :
    (∑ x : L, f x)^3=∑ x : L, ∑ y : L, ∑ z : L, f x*f y*f z := by
  classical
  symm
  calc
    _ = ∑ x : L, ∑ y : L, (f x*f y)*(∑ z : L, f z) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = ∑ x : L, (f x*(∑ y : L, f y))*(∑ z : L, f z) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul,← Finset.mul_sum]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      ring

/-- The Walsh first moment follows from additive orthogonality. -/
theorem axisWalsh_first (ψ : L → ℂ) (s : ℕ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) (hF0 : dobbertin s (0 : L)=0) :
    (∑ v : L, axisWalsh ψ s v)=(Fintype.card L : ℂ) := by
  classical
  unfold axisWalsh
  rw [Finset.sum_comm]
  have he : (∑ x : L, ∑ v : L, ψ (v*x+dobbertin s x))=
      ∑ x : L, ((if x=0 then (Fintype.card L : ℂ) else 0)*ψ (dobbertin s x)) := by
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [hadd]
    rw [← Finset.sum_mul,additive_sum_diagonal ψ hzero hadd hnontrivial]
  rw [he]
  simp [ite_mul,hF0,hzero]

/-- Full third moment: orthogonality imposes x+y+z=0 and the
third coordinate is uniquely x+y. No APN property is used here. -/
theorem axisWalsh_third (ψ : L → ℂ) (s : ℕ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ v : L, (axisWalsh ψ s v)^3)=(Fintype.card L : ℂ)*axisTriple ψ s := by
  classical
  unfold axisWalsh
  simp_rw [cube_sum_expansion]
  rw [Finset.sum_comm]
  have he :
      (∑ x : L, ∑ v : L, ∑ y : L, ∑ z : L,
        ψ (v*x+dobbertin s x)*ψ (v*y+dobbertin s y)*ψ (v*z+dobbertin s z))=
      ∑ x : L, ∑ y : L, ∑ z : L, ∑ v : L,
        ψ (v*x+dobbertin s x)*ψ (v*y+dobbertin s y)*ψ (v*z+dobbertin s z) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  rw [he]
  have hsum : ∀ x y z : L,
      (∑ v : L,
        ψ (v*x+dobbertin s x)*ψ (v*y+dobbertin s y)*ψ (v*z+dobbertin s z))=
      (if x+y+z=0 then (Fintype.card L : ℂ) else 0)*
        ψ (dobbertin s x+dobbertin s y+dobbertin s z) := by
    intro x y z
    calc
      _ = ∑ v : L, ψ (v*(x+y+z))*ψ (dobbertin s x+dobbertin s y+dobbertin s z) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← hadd,← hadd,← hadd]
        congr 1
        ring
      _ = _ := by
        rw [← Finset.sum_mul,additive_sum_diagonal ψ hzero hadd hnontrivial]
  simp_rw [hsum]
  unfold axisTriple
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hz : ∀ z : L, x+y+z=0 ↔ z=x+y := by
    intro z
    constructor
    · intro h
      by_contra hn
      have hh := add_ne_zero_of_ne_charTwo hn
      exact hh (by simpa only [add_comm z (x+y)] using h)
    · intro h
      rw [h,add_self_charTwo]
  simp_rw [hz,ite_mul,zero_mul]
  simp

/-- Monomial homogeneity, used to normalize the first coordinate
of a nondegenerate ordered triple. -/
theorem dobbertin_mul (s : ℕ) (x y : L) :
    dobbertin s (x*y)=dobbertin s x*dobbertin s y := by
  unfold dobbertin
  exact mul_pow _ _ _

theorem axisDelta_square (s : ℕ) (u : L) :
    axisDelta s (u^2)= (axisDelta s u)^2 := by
  have h : (u+1)^2=u^2+1 := by rw [square_add_charTwo,one_pow]
  have hp : ∀ x : L, dobbertin s (x^2)=(dobbertin s x)^2 := by
    intro x
    unfold dobbertin
    rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (dobbertinExponent s)]
  unfold axisDelta
  rw [square_add_charTwo (1+dobbertin s u) (dobbertin s (u+1)),
    square_add_charTwo (1 : L) (dobbertin s u),one_pow,← h,hp u,hp (u+1)]

set_option maxHeartbeats 1500000 in
/-- Frobenius identifies the two cubic-character axis sums. -/
theorem axisTrace_square_character (χ : L → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b) (s : ℕ) :
    (∑ u : L, (χ (axisDelta s u))^2)=axisTrace s χ := by
  classical
  let e : L ≃ L := Equiv.ofBijective (fun x : L => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  calc
    _ = ∑ u : L, χ (axisDelta s (u^2)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [axisDelta_square,pow_two (axisDelta s u),hmul,pow_two]
    _ = _ := by
      have hs := Equiv.sum_comp e (fun u : L => χ (axisDelta s u))
      change (∑ u : L, χ (axisDelta s (u^2)))=∑ u : L, χ (axisDelta s u) at hs
      exact hs

end WalshMoments
end ApnRigidity
