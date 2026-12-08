import ApnRigidity.QuinticPolar

open scoped BigOperators Classical

namespace ApnRigidity

section QuinticGauss
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

noncomputable def traceZeroDomain (j : ℕ) : Finset L :=
  Finset.univ.filter (fun x : L => quinticT (4^j) x=0)

noncomputable def quinticFixedDomain (j : ℕ) : Finset L :=
  Finset.univ.filter (fun x : L => x^(4^j)=x)

@[simp] theorem mem_traceZeroDomain (j : ℕ) (x : L) :
    x ∈ (traceZeroDomain j : Finset L) ↔ quinticT (4^j) x=0 := by
  simp [traceZeroDomain]

@[simp] theorem mem_quinticFixedDomain (j : ℕ) (x : L) :
    x ∈ (quinticFixedDomain j : Finset L) ↔ x^(4^j)=x := by
  simp [quinticFixedDomain]

theorem traceZero_add_mem (j : ℕ) (x y : L)
    (hx : x ∈ traceZeroDomain j) (hy : y ∈ traceZeroDomain j) :
    x+y ∈ traceZeroDomain j := by
  rw [mem_traceZeroDomain,quinticT_add,(mem_traceZeroDomain j x).mp hx,
    (mem_traceZeroDomain j y).mp hy,add_zero]

/-- Relative trace and its kernel give a direct product decomposition
of the underlying finite sets. -/
theorem quintic_trace_card_product (j : ℕ)
    (hcard : Fintype.card L=(4^j)^5) :
    Fintype.card L=(traceZeroDomain j : Finset L).card*(quinticFixedDomain j : Finset L).card := by
  classical
  calc
    _ = (Finset.univ : Finset L).card := by simp
    _ = ((traceZeroDomain j : Finset L) ×ˢ (quinticFixedDomain j : Finset L)).card := by
      apply Finset.card_bij (fun x _ => (x+quinticT (4^j) x,quinticT (4^j) x))
      · intro x _
        have hf := quinticT_fixed j x hcard
        rw [Finset.mem_product,mem_traceZeroDomain,mem_quinticFixedDomain]
        exact ⟨by rw [quinticT_add,quinticT_fixed_scalar _ _ hf,add_self_charTwo],hf⟩
      · intro x hx y hy he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        change x+quinticT (4^j) x=y+quinticT (4^j) y at h1
        change quinticT (4^j) x=quinticT (4^j) y at h2
        rw [h2] at h1
        exact add_right_cancel h1
      · intro p hp
        obtain ⟨hv,ht⟩ := Finset.mem_product.mp hp
        have hv0 := (mem_traceZeroDomain j p.1).mp hv
        have htf := (mem_quinticFixedDomain j p.2).mp ht
        refine ⟨p.1+p.2,Finset.mem_univ _,?_⟩
        have he : quinticT (4^j) (p.1+p.2)=p.2 := by
          rw [quinticT_add,hv0,quinticT_fixed_scalar _ _ htf,zero_add]
        rw [he,add_assoc,add_self_charTwo,add_zero]
    _ = _ := Finset.card_product _ _

theorem traceZero_card_of_fixed_card (j : ℕ)
    (hcard : Fintype.card L=(4^j)^5)
    (hfixed : (quinticFixedDomain j : Finset L).card=4^j) :
    (traceZeroDomain j : Finset L).card=(4^j)^4 := by
  have he := quintic_trace_card_product (L:=L) j hcard
  rw [hcard,hfixed,show ((4 : ℕ)^j)^5=((4^j)^4)*(4^j) by rw [← pow_succ]] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < (4 : ℕ))) he.symm

/-- Translation by a trace-zero vector is a permutation of the exact
finite trace kernel. -/
theorem traceZero_translate_sum (j : ℕ) (f : L → ℂ) (a : L)
    (ha : a ∈ traceZeroDomain j) :
    (∑ x ∈ (traceZeroDomain j : Finset L), f (x+a))=
      ∑ x ∈ (traceZeroDomain j : Finset L), f x := by
  classical
  apply Finset.sum_bij (fun x _ => x+a)
  · intro x hx
    exact traceZero_add_mem j x a hx ha
  · intro x hx y hy he
    exact add_right_cancel he
  · intro y hy
    refine ⟨y+a,traceZero_add_mem j y a hy ha,?_⟩
    rw [add_assoc,add_self_charTwo,add_zero]
  · intros
    rfl

theorem traceZero_pairing_sum (ψ : L → ℂ) (j : ℕ) (c : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (hc : c ∈ traceZeroDomain j) :
    (∑ x ∈ (traceZeroDomain j : Finset L), ψ (c*x))=
      if c=0 then ((traceZeroDomain j : Finset L).card : ℂ) else 0 := by
  classical
  by_cases hc0 : c=0
  · simp [hc0,hzero]
  · rw [if_neg hc0]
    obtain ⟨a,hat,han⟩ := quintic_trace_pairing_witness ψ j c hcard hzero hadd
      hsquare hnontrivial hc0 ((mem_traceZeroDomain j c).mp hc)
    have ha := (mem_traceZeroDomain j a).mpr hat
    have he := traceZero_translate_sum j (fun x => ψ (c*x)) a ha
    have hterm : ∀ x : L, ψ (c*(x+a))= -ψ (c*x) := by
      intro x
      rw [mul_add,hadd,han,mul_neg_one]
    change (∑ x ∈ (traceZeroDomain j : Finset L), ψ (c*(x+a)))=_ at he
    simp_rw [hterm,Finset.sum_neg_distrib] at he
    linear_combination -he/2

noncomputable def quinticGauss (ψ : L → ℂ) (j : ℕ) (A B : L) : ℂ :=
  ∑ v ∈ (traceZeroDomain j : Finset L), quinticQuadratic ψ (4^j) A B v

theorem quinticQuadratic_square (ψ : L → ℂ) (s : ℕ) (A B v : L)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    (quinticQuadratic ψ s A B v)^2=1 := by
  unfold quinticQuadratic
  rw [pow_two,← hadd,add_self_charTwo,hzero]

theorem quinticQuadratic_zero (ψ : L → ℂ) (j : ℕ) (A B : L)
    (hzero : ψ 0=1) :
    quinticQuadratic ψ (4^j) A B 0=1 := by
  have hs : (4 : ℕ)^j ≠ 0 := pow_ne_zero _ (by decide)
  unfold quinticQuadratic quinticE2
  simp [zero_pow hs,zero_pow (pow_ne_zero 2 hs),
    zero_pow (pow_ne_zero 3 hs),zero_pow (pow_ne_zero 4 hs),hzero]

theorem quinticRadical_zero (s : ℕ) (A B : L) :
    quinticRadical s A B 0=0 := by
  have hr : fieldSquareRoot (0 : L)=0 := by
    apply eq_of_square_eq_charTwo
    rw [fieldSquareRoot_sq,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp [quinticRadical,hr]

/-- The nonzero parameter Gauss sum has squared magnitude equal to
the cardinality of the actual relative trace kernel. The proof
expands the two sums and reindexes one variable by translation. -/
theorem quinticGauss_square (ψ : L → ℂ) (j : ℕ) (A B : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (quinticGauss ψ j A B)^2=((traceZeroDomain j : Finset L).card : ℂ) := by
  classical
  let V : Finset L := traceZeroDomain j
  let q : L → ℂ := quinticQuadratic ψ (4^j) A B
  let R : L → L := quinticRadical (4^j) A B
  change (∑ x ∈ V, q x)^2=_
  rw [pow_two,Finset.sum_mul]
  have he :
      (∑ x ∈ V, q x*(∑ y ∈ V, q y))=
        ∑ x ∈ V, ∑ z ∈ V, q z*ψ (R z*x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← traceZero_translate_sum j q x hx,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    change q x*quinticQuadratic ψ (4^j) A B (z+x)=_
    rw [quinticQuadratic_polar ψ j A B z x hzero hadd hsquare hB
      ((mem_traceZeroDomain j z).mp hz) ((mem_traceZeroDomain j x).mp hx)]
    change q x*(q z*q x*ψ (R z*x))=_
    calc
      _ = (q x)^2*(q z*ψ (R z*x)) := by ring
      _ = _ := by rw [quinticQuadratic_square ψ (4^j) A B x hzero hadd,one_mul]
  rw [he,Finset.sum_comm]
  have hzsum :
      (∑ z ∈ V, ∑ x ∈ V, q z*ψ (R z*x))=
      ∑ z ∈ V, if z=0 then (V.card : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [← Finset.mul_sum]
    have hr : R z ∈ traceZeroDomain j := (mem_traceZeroDomain j _).mpr
      (quinticRadical_trace_zero j A B z hA hB ((mem_traceZeroDomain j z).mp hz))
    change q z*(∑ x ∈ (traceZeroDomain j : Finset L), ψ (R z*x))=_
    rw [traceZero_pairing_sum ψ j (R z) hcard hzero hadd hsquare hnontrivial hr]
    by_cases hz0 : z=0
    · subst z
      simp only [R,q,V,quinticRadical_zero,if_pos rfl,
        quinticQuadratic_zero ψ j A B hzero,one_mul]
    · have hR := quinticRadical_ne_zero j A B z hcard hA hB hAB hz0
        ((mem_traceZeroDomain j z).mp hz)
      simp [R,hR,hz0]
  rw [hzsum]
  have h0 : (0 : L) ∈ V := (mem_traceZeroDomain j 0).mpr (quinticT_zero j)
  have hs : (∑ z ∈ V, if z=0 then (V.card : ℂ) else 0)=(V.card : ℂ) := by simp [h0]
  exact hs

end QuinticGauss
end ApnRigidity
