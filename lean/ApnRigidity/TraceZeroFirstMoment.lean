import ApnRigidity.TraceZeroAverage

open scoped BigOperators Classical

namespace ApnRigidity

section TraceZeroFirstMoment
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

noncomputable def fixedGoldZero (ψ : L → ℂ) (j : ℕ) (b : L) : ℂ :=
  ∑ x ∈ (quinticFixedDomain j : Finset L), ψ (b*x^3)

/-- Removing the zero vector subtracts precisely one from the
nonzero-frequency flat quintic sum. -/
theorem traceZero_symmetric_nonzero_sum {K : Type*} [Field K] [Fintype K]
    (i : K →+* L) (ψ : L → ℂ) (j : ℕ) (A B : L)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B) (hA0 : A ≠ 0)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ v ∈ (traceZeroNonzero j : Finset L),
      ψ (A*quinticE3 (4^j) v+B*quinticE2 (4^j) v))=
      ((4 : ℂ)^j)^2-1 := by
  classical
  let f : L → ℂ := fun v =>
    ψ (A*quinticE3 (4^j) v+B*quinticE2 (4^j) v)
  have h0 : (0 : L) ∈ traceZeroDomain j :=
    (mem_traceZeroDomain j 0).mpr (quinticT_zero j)
  have hz : f 0=1 := by
    have hs : (4 : ℕ)^j ≠ 0 := pow_ne_zero _ (by decide)
    simp [f,quinticE2,quinticE3,zero_pow hs,zero_pow (pow_ne_zero 2 hs),
      zero_pow (pow_ne_zero 3 hs),zero_pow (pow_ne_zero 4 hs),hzero]
  have he := Finset.sum_erase_add (traceZeroDomain j) f h0
  change (∑ v ∈ (traceZeroNonzero j : Finset L), f v)+f 0=
    ∑ v ∈ (traceZeroDomain j : Finset L), f v at he
  rw [hz] at he
  have hg := quinticGauss_value i ψ j A B hj hK hcard hA hB hzero hadd hsquare
    hnontrivial
  rw [quinticGauss_symmetric ψ j A B hA hzero hadd hsquare,
    if_neg (fun h => hA0 h.1)] at hg
  change (∑ v ∈ (traceZeroDomain j : Finset L), f v)=_ at hg
  change (∑ v ∈ (traceZeroNonzero j : Finset L), f v)=_
  linear_combination he+hg

/-- At fixed nonzero b the entire trace-zero scaled Walsh sum
reduces to a single base-field cubic Gauss sum. -/
theorem traceZeroScaledWalsh_sum {K : Type*} [Field K] [Fintype K]
    (i : K →+* L) (ψ : L → ℂ) (j : ℕ) (b : L)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hb : b ∈ fixedNonzero j)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ v ∈ (traceZeroNonzero j : Finset L), traceZeroScaledWalsh ψ j v b)=
      (((4 : ℂ)^j)^2-1)*fixedGoldZero ψ j b := by
  classical
  obtain ⟨hb0,hbf⟩ := (mem_fixedNonzero j b).mp hb
  unfold traceZeroScaledWalsh fixedGoldZero
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hxf := (mem_quinticFixedDomain j x).mp hx
  have hB : (b*x)^(4^j)=b*x := by rw [mul_pow,hbf,hxf]
  have he : ∀ v : L,
      ψ (b*(x^3+quinticE2 (4^j) v*x+quinticE3 (4^j) v))=
      ψ (b*x^3)*ψ (b*quinticE3 (4^j) v+(b*x)*quinticE2 (4^j) v) := by
    intro v
    rw [← hadd]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,traceZero_symmetric_nonzero_sum i ψ j b (b*x)
    hj hK hcard hbf hB hb0 hzero hadd hsquare hnontrivial]
  ring

/-- All trace-zero first moments at once, for any cube-invariant
weight. This is the exact projective-average identity needed by
§80(2), without enumerating the signed multiplicity table. -/
theorem traceZeroWalsh_weighted_first {K : Type*} [Field K] [Fintype K]
    (i : K →+* L) (ψ ν : L → ℂ) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hν : ∀ t a : L, t ≠ 0 → ν (t^3*a)=ν a)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    ((fixedNonzero j : Finset L).card : ℂ)*
      (∑ a ∈ (traceZeroNonzero j : Finset L),
        ν (quinticN (4^j) a)*traceZeroWalsh ψ j a)=
      (((4 : ℂ)^j)^2-1)*
        (∑ b ∈ (fixedNonzero j : Finset L), ν (1/b)*fixedGoldZero ψ j b) := by
  classical
  rw [traceZeroWalsh_average ψ ν j hcard hν,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.mul_sum,traceZeroScaledWalsh_sum i ψ j b hj hK hcard hb
    hzero hadd hsquare hnontrivial]
  ring

end TraceZeroFirstMoment
end ApnRigidity
