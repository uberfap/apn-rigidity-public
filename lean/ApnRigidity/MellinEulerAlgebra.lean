import ApnRigidity.RefinementFourier
import ApnRigidity.KernelMellin

open scoped BigOperators Classical

namespace ApnRigidity

section MellinKernel
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def mellinTransform (η f : K → ℂ) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k : K => k≠0), η k*f k

theorem multiplicative_scale_nonzero_sum (f : K → ℂ) (u : K) (hu : u≠0) :
    (∑ k ∈ Finset.univ.filter (fun k : K => k≠0), f (u*k))=
      ∑ k ∈ Finset.univ.filter (fun k : K => k≠0), f k := by
  classical
  rw [nonzero_sum_complete (fun k : K => f (u*k)),nonzero_sum_complete f,mul_zero]
  have he := Equiv.sum_comp (scaleEquivGC u hu) f
  change (∑ k : K, f (u*k))=_ at he
  rw [he]

/-- Every Mellin frequency of the ordinary Kloosterman kernel is
exactly the square of the corresponding Gauss sum. No primitivity
or cubic order is required. -/
theorem mellin_ordinaryKl (η ψ : K → ℂ)
    (hη0 : η 0=0) (hmul : ∀ a b, η (a*b)=η a*η b)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    mellinTransform η (ordinaryKl ψ)=(gaussSumK η ψ)^2 := by
  classical
  let S : Finset K := Finset.univ.filter (fun x : K => x≠0)
  let G := gaussSumK η ψ
  have hG : (∑ x ∈ S, η x*ψ x)=G := by
    unfold S G gaussSumK
    rw [nonzero_sum_complete]
    simp [hη0]
  unfold mellinTransform ordinaryKl
  change (∑ k ∈ S, η k*(∑ u ∈ S, ψ (u+k/u)))=G^2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he :
      (∑ u ∈ S, ∑ k ∈ S, η k*ψ (u+k/u))=
      ∑ u ∈ S, (η u*ψ u)*G := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 := (Finset.mem_filter.mp hu).2
    calc
      _=∑ v ∈ S, η (u*v)*ψ (u+(u*v)/u) := by
        exact (multiplicative_scale_nonzero_sum
          (fun k : K => η k*ψ (u+k/u)) u hu0).symm
      _=∑ v ∈ S, (η u*ψ u)*(η v*ψ v) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hmul,show u*v/u=v by field_simp [hu0],hadd]
        ring
      _=_ := by rw [← Finset.mul_sum,hG]
  rw [he,← Finset.sum_mul,hG,pow_two]

/-- The nonzero-frequency transform at the trivial character is
one, obtained without evaluating a single individual Kl value. -/
theorem ordinaryKl_nonzero_sum (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    (∑ k ∈ Finset.univ.filter (fun k : K => k≠0), ordinaryKl ψ k)=1 := by
  classical
  let η : K → ℂ := fun x => if x=0 then 0 else 1
  have hz : η 0=0 := by simp [η]
  have hm : ∀ a b : K, η (a*b)=η a*η b := by
    intro a b
    by_cases ha : a=0 <;> by_cases hb : b=0 <;>
      simp [η,ha,hb,mul_ne_zero]
  have he := mellin_ordinaryKl η ψ hz hm hadd
  have hG : gaussSumK η ψ= -1 := by
    unfold gaussSumK
    have ht : ∀ x : K, η x*ψ x=if x=0 then 0 else ψ x := by
      intro x
      by_cases hx : x=0 <;> simp [η,hx]
    simp_rw [ht]
    have hs : (∑ x : K, if x=0 then (0 : ℂ) else ψ x)=
        ∑ x ∈ Finset.univ.filter (fun x : K => x≠0), ψ x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x=0 <;> simp [hx]
    rw [hs,nonzero_sum_complete,hzero]
    have ha : (∑ x : K, ψ x)=0 := by
      simpa only [one_mul] using additive_sum_zero_scaled ψ hadd hn 1 one_ne_zero
    rw [ha]
    ring
  rw [hG] at he
  have hf : mellinTransform η (ordinaryKl ψ)=
      ∑ k ∈ Finset.univ.filter (fun k : K => k≠0), ordinaryKl ψ k := by
    unfold mellinTransform
    apply Finset.sum_congr rfl
    intro k hk
    simp [η,(Finset.mem_filter.mp hk).2]
  rw [hf] at he
  simpa using he

end MellinKernel

section EulerAlgebra

/-- The exact Newton polynomials for the reciprocal roots of a
degree-two Euler polynomial, with the positive coefficient convention
1+A Z+B Z² used in §81. -/
def eulerPower : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => -2
  | 1, A, _ => A
  | n+2, A, B => -A*eulerPower (n+1) A B-B*eulerPower n A B

theorem eulerPower_three (A B : ℂ) :
    eulerPower 3 A B=A^3-3*A*B := by
  norm_num [eulerPower]
  ring

theorem eulerPower_five (A B : ℂ) :
    eulerPower 5 A B=A^5-5*A^3*B+5*A*B^2 := by
  norm_num [eulerPower]
  ring

/-- Algebraic factorization of the fifth logarithmic coefficient.
The self-dual intensity identity A²=B X is the only input. -/
theorem eulerPower_five_intensity (A B X : ℂ) (h : A^2=B*X) :
    eulerPower 5 A B=B^2*A*(X^2-5*X+5) := by
  rw [eulerPower_five]
  calc
    _=A*((A^2)^2-5*A^2*B+5*B^2) := by ring
    _=_ := by rw [h]; ring

/-- Sum-level determinant cancellation: the constant term 5 is
removed exactly by the off-diagonal Parseval identity. This lemma
is algebraic and does not assume the degree-five Euler lift. -/
theorem eulerPower_five_cancel {I : Type*} [Fintype I]
    (A B X D p : I → ℂ) (c : ℂ)
    (hX : ∀ i, (A i)^2=B i*X i)
    (hB : ∀ i, p i*(B i)^2=c)
    (hpair : (∑ i : I, A i*D i)=0) :
    (∑ i : I, p i*eulerPower 5 (A i) (B i)*D i)=
      c*(∑ i : I, A i*D i*X i*(X i-5)) := by
  classical
  have he :
      (∑ i : I, p i*eulerPower 5 (A i) (B i)*D i)=
      ∑ i : I, (c*(A i*D i*X i*(X i-5))+5*c*(A i*D i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eulerPower_five_intensity _ _ _ (hX i)]
    calc
      _=(p i*(B i)^2)*(A i*D i*(X i^2-5*X i+5)) := by ring
      _=_ := by rw [hB i]; ring
  rw [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hpair,mul_zero,add_zero]

end EulerAlgebra
end ApnRigidity
