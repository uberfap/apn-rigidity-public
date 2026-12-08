import ApnRigidity.OutputMoments

open scoped BigOperators Classical

namespace ApnRigidity

section OutputTriple
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- Number of ordered zero-output triples with prescribed input sum.
The third coordinate is determined by the first two. -/
noncomputable def outputTripleCount (s : ℕ) (t : L) : ℂ :=
  ∑ x : L, ∑ y : L,
    if dobbertin s x+dobbertin s y+dobbertin s (t+x+y)=0 then 1 else 0

/-- Homogeneity makes the zero-output count constant at all
nonzero input sums. -/
theorem outputTripleCount_nonzero (s : ℕ) (t : L) (ht : t≠0) :
    outputTripleCount s t=outputTripleCount s (1 : L) := by
  classical
  unfold outputTripleCount
  let e := scaleEquivGC t ht
  have he := Equiv.sum_comp e (fun x : L => ∑ y : L,
    if dobbertin s x+dobbertin s y+dobbertin s (t+x+y)=0 then (1 : ℂ) else 0)
  change (∑ x : L, ∑ y : L,
    if dobbertin s (t*x)+dobbertin s y+dobbertin s (t+t*x+y)=0 then (1 : ℂ) else 0)=_ at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  have hf := Equiv.sum_comp e (fun y : L =>
    if dobbertin s (t*x)+dobbertin s y+dobbertin s (t+t*x+y)=0 then (1 : ℂ) else 0)
  change (∑ y : L,
    if dobbertin s (t*x)+dobbertin s (t*y)+dobbertin s (t+t*x+t*y)=0 then (1 : ℂ) else 0)=_ at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro y _
  rw [show t+t*x+t*y=t*(1+x+y) by ring,
    dobbertin_mul s t x,dobbertin_mul s t y,dobbertin_mul s t (1+x+y),
    ← mul_add,← mul_add]
  have hF : dobbertin s t≠0 := by unfold dobbertin; exact pow_ne_zero _ ht
  simp [hF]

/-- APN excludes all nondegenerate triples with both input and
output sum zero. At fixed nonzero x there are exactly two y. -/
theorem outputTripleCount_zero (j : ℕ)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L)) :
    outputTripleCount (4^j) (0 : L)=3*(Fintype.card L : ℂ)-2 := by
  classical
  let s := 4^j
  have hF0 : dobbertin s (0 : L)=0 := dobbertin_zero_of_parameter j
  unfold outputTripleCount
  simp only [zero_add]
  have he : ∀ x y : L,
      dobbertin s x+dobbertin s y+dobbertin s (x+y)=0 ↔
        x=0 ∨ y=0 ∨ y=x := by
    intro x y
    by_cases hx : x=0
    · simp [hx,hF0,add_self_charTwo]
    · have hF : dobbertin s x≠0 := dobbertin_ne_zero_of_parameter j x hx
      have hy : y=x*(y/x) := by field_simp [hx] <;> ring
      have hz : x+y=x*(y/x+1) := by field_simp [hx] <;> ring
      have hfactor :
          dobbertin s x+dobbertin s y+dobbertin s (x+y)=
            dobbertin s x*axisDelta s (y/x) := by
        conv_lhs => rw [hz]
        have hfy : dobbertin s y=dobbertin s x*dobbertin s (y/x) := by
          calc
            _=dobbertin s (x*(y/x)) := congrArg (dobbertin s) hy
            _=_ := dobbertin_mul s x (y/x)
        rw [hfy,dobbertin_mul s x (y/x+1)]
        unfold axisDelta
        ring
      rw [hfactor,mul_eq_zero,or_iff_right hF,or_iff_right hx]
      constructor
      · intro h
        rcases axisDelta_eq_zero_of_APN j hAPN (y/x) h with h | h
        · left
          rw [hy,h,mul_zero]
        · right
          rw [hy,h,mul_one]
      · rintro (rfl | rfl)
        · rw [zero_div]
          exact (axisDelta_zero_one s hF0).1
        · rw [div_self hx]
          exact (axisDelta_zero_one s hF0).2
  have hsum : (∑ x : L, ∑ y : L, if dobbertin s x+dobbertin s y+dobbertin s (x+y)=0 then (1 : ℂ) else 0)=
      ∑ x : L, ∑ y : L, if x=0 ∨ y=0 ∨ y=x then (1 : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x=0 ∨ y=0 ∨ y=x
    · rw [if_pos ((he x y).mpr h),if_pos h]
    · rw [if_neg (fun h' => h ((he x y).mp h')),if_neg h]
  change (∑ x : L, ∑ y : L, if dobbertin s x+dobbertin s y+dobbertin s (x+y)=0 then (1 : ℂ) else 0)=_
  rw [hsum]
  have hs : ∀ x : L, (∑ y : L, if x=0 ∨ y=0 ∨ y=x then (1 : ℂ) else 0)=
      if x=0 then (Fintype.card L : ℂ) else 2 := by
    intro x
    by_cases hx : x=0
    · simp [hx]
    · rw [if_neg hx]
      have hsplit : ∀ y : L,
          (if x=0 ∨ y=0 ∨ y=x then (1 : ℂ) else 0)=
            (if y=0 then 1 else 0)+(if y=x then 1 else 0) := by
        intro y
        by_cases hy : y=0
        · subst y
          simp [hx,Ne.symm (show x ≠ 0 from hx)]
        · by_cases hyx : y=x <;> simp [hx,hy,hyx]
      simp_rw [hsplit,Finset.sum_add_distrib]
      simp
      <;> norm_num
  simp_rw [hs]
  have hsplit : ∀ x : L, (if x=0 then (Fintype.card L : ℂ) else 2)=
      2+(if x=0 then (Fintype.card L : ℂ)-2 else 0) := by
    intro x
    by_cases hx : x=0 <;> simp [hx] <;> ring
  simp_rw [hsplit,Finset.sum_add_distrib]
  simp [nsmul_eq_mul]
  <;> ring

/-- Both total triple count and signed output third moment arise
from the same Fourier orthogonality identity. -/
theorem outputTriple_fourier (ψ : L → ℂ) (s : ℕ) (c : L)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t≠1) :
    (∑ a : L, (∑ x : L, ψ (c*x+a*dobbertin s x))^3)=
      (Fintype.card L : ℂ)*(∑ t : L, ψ (c*t)*outputTripleCount s t) := by
  classical
  simp_rw [cube_sum_expansion]
  rw [Finset.sum_comm]
  have he :
      (∑ x : L, ∑ a : L, ∑ y : L, ∑ z : L,
        ψ (c*x+a*dobbertin s x)*ψ (c*y+a*dobbertin s y)*ψ (c*z+a*dobbertin s z))=
      ∑ x : L, ∑ y : L, ∑ z : L, ∑ a : L,
        ψ (c*x+a*dobbertin s x)*ψ (c*y+a*dobbertin s y)*ψ (c*z+a*dobbertin s z) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  rw [he]
  have hs : ∀ x y z : L,
      (∑ a : L, ψ (c*x+a*dobbertin s x)*ψ (c*y+a*dobbertin s y)*
        ψ (c*z+a*dobbertin s z))=
      (Fintype.card L : ℂ)*(ψ (c*(x+y+z))*
        (if dobbertin s x+dobbertin s y+dobbertin s z=0 then 1 else 0)) := by
    intro x y z
    calc
      _=∑ a : L, ψ (c*(x+y+z))*ψ (a*(dobbertin s x+dobbertin s y+dobbertin s z)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← hadd,← hadd,← hadd]
        congr 1
        ring
      _=_ := by
        rw [← Finset.mul_sum,additive_sum_diagonal ψ hzero hadd hnontrivial]
        by_cases h : dobbertin s x+dobbertin s y+dobbertin s z=0
        · simp [h,mul_comm]
        · simp [h]
  simp_rw [hs,← Finset.mul_sum]
  congr 1
  unfold outputTripleCount
  simp_rw [Finset.mul_sum]
  have hswap₀ : (∑ t : L, ∑ x : L, ∑ y : L,
      ψ (c*t)*(if dobbertin s x+dobbertin s y+dobbertin s (t+x+y)=0 then (1 : ℂ) else 0))=
      ∑ x : L, ∑ t : L, ∑ y : L,
        ψ (c*t)*(if dobbertin s x+dobbertin s y+dobbertin s (t+x+y)=0 then 1 else 0) := Finset.sum_comm
  rw [hswap₀]
  have hswap :
      (∑ x : L, ∑ t : L, ∑ y : L,
        ψ (c*t)*(if dobbertin s x+dobbertin s y+dobbertin s (t+x+y)=0 then 1 else 0))=
      ∑ x : L, ∑ y : L, ∑ t : L,
        ψ (c*t)*(if dobbertin s x+dobbertin s y+dobbertin s (t+x+y)=0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have h := Equiv.sum_comp (translationEquivOC (x+y)) (fun z : L =>
    ψ (c*(x+y+z))*(if dobbertin s x+dobbertin s y+dobbertin s z=0 then (1 : ℂ) else 0))
  change (∑ t : L, ψ (c*(x+y+(t+(x+y))))*
    (if dobbertin s x+dobbertin s y+dobbertin s (t+(x+y))=0 then (1 : ℂ) else 0))=_ at h
  have hsum : ∀ t : L, x+y+(t+(x+y))=t := by
    intro t
    rw [add_comm t (x+y),← add_assoc,add_self_charTwo,zero_add]
  simp_rw [hsum,← add_assoc] at h
  exact h.symm

end OutputTriple
end ApnRigidity
