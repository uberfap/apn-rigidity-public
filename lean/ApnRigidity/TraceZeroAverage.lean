import ApnRigidity.QuinticDistribution

open scoped BigOperators Classical

namespace ApnRigidity

section TraceZeroAverage
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

noncomputable def traceZeroNonzero (j : ℕ) : Finset L :=
  (traceZeroDomain j).erase 0

noncomputable def fixedNonzero (j : ℕ) : Finset L :=
  (quinticFixedDomain j).erase 0

@[simp] theorem mem_traceZeroNonzero (j : ℕ) (x : L) :
    x ∈ traceZeroNonzero j ↔ x ≠ 0 ∧ quinticT (4^j) x=0 := by
  simp [traceZeroNonzero]

@[simp] theorem mem_fixedNonzero (j : ℕ) (x : L) :
    x ∈ fixedNonzero j ↔ x ≠ 0 ∧ x^(4^j)=x := by
  simp [fixedNonzero]

theorem quinticE3_scale (s : ℕ) (t x : L) (ht : t^s=t) :
    quinticE3 s (t*x)=t^3*quinticE3 s x := by
  unfold quinticE3
  simp only [mul_pow,ht,fixed_pow_iterate s 2 t ht,
    fixed_pow_iterate s 3 t ht,fixed_pow_iterate s 4 t ht]
  ring

/-- Scalar multiplication permutes the actual trace-zero nonzero set. -/
theorem traceZeroNonzero_scale_sum (j : ℕ) (f : L → ℂ) (t : L)
    (ht : t ∈ fixedNonzero j) :
    (∑ v ∈ (traceZeroNonzero j : Finset L), f (t*v))=
      ∑ v ∈ (traceZeroNonzero j : Finset L), f v := by
  classical
  obtain ⟨ht0,htf⟩ := (mem_fixedNonzero j t).mp ht
  apply Finset.sum_bij (fun v _ => t*v)
  · intro v hv
    obtain ⟨hv0,hvT⟩ := (mem_traceZeroNonzero j v).mp hv
    exact (mem_traceZeroNonzero j _).mpr ⟨mul_ne_zero ht0 hv0,by
      rw [quinticT_scale _ t v htf,hvT,mul_zero]⟩
  · intro v _ w _ h
    exact mul_left_cancel₀ ht0 h
  · intro w hw
    obtain ⟨hw0,hwT⟩ := (mem_traceZeroNonzero j w).mp hw
    have hi : (1/t)^(4^j)=1/t := by rw [div_pow,one_pow,htf]
    refine ⟨(1/t)*w,(mem_traceZeroNonzero j _).mpr
      ⟨mul_ne_zero (div_ne_zero one_ne_zero ht0) hw0,by
        rw [quinticT_scale _ _ _ hi,hwT,mul_zero]⟩,?_⟩
    field_simp [ht0]
  · intros
    rfl

theorem fixed_scale_sum (j : ℕ) (f : L → ℂ) (t : L)
    (ht : t ∈ fixedNonzero j) :
    (∑ x ∈ (quinticFixedDomain j : Finset L), f (t*x))=
      ∑ x ∈ (quinticFixedDomain j : Finset L), f x := by
  classical
  obtain ⟨ht0,htf⟩ := (mem_fixedNonzero j t).mp ht
  apply Finset.sum_bij (fun x _ => t*x)
  · intro x hx
    apply (mem_quinticFixedDomain j _).mpr
    rw [mul_pow,htf,(mem_quinticFixedDomain j x).mp hx]
  · intro x _ y _ h
    exact mul_left_cancel₀ ht0 h
  · intro y hy
    refine ⟨y/t,(mem_quinticFixedDomain j _).mpr (by
      rw [div_pow,(mem_quinticFixedDomain j y).mp hy,htf]),?_⟩
    field_simp [ht0]
  · intros
    rfl

noncomputable def traceZeroWalsh (ψ : L → ℂ) (j : ℕ) (a : L) : ℂ :=
  ∑ x ∈ (quinticFixedDomain j : Finset L),
    ψ ((x^3+quinticE2 (4^j) a*x+quinticE3 (4^j) a)/quinticN (4^j) a)

noncomputable def traceZeroScaledWalsh (ψ : L → ℂ) (j : ℕ) (v b : L) : ℂ :=
  ∑ x ∈ (quinticFixedDomain j : Finset L),
    ψ (b*(x^3+quinticE2 (4^j) v*x+quinticE3 (4^j) v))

/-- The projective rescaling is implemented without choosing a
projective transversal. Both scalar and Gold variable are reindexed
by actual finite permutations. -/
theorem traceZeroWalsh_scale (ψ : L → ℂ) (j : ℕ) (t v : L)
    (ht : t ∈ fixedNonzero j) (hv : v ≠ 0) :
    traceZeroWalsh ψ j (t*v)=
      traceZeroScaledWalsh ψ j v (1/(t^2*quinticN (4^j) v)) := by
  obtain ⟨ht0,htf⟩ := (mem_fixedNonzero j t).mp ht
  have hn := quinticN_ne_zero (4^j) v hv
  unfold traceZeroWalsh traceZeroScaledWalsh
  rw [← fixed_scale_sum j (fun x => ψ ((x^3+quinticE2 (4^j) (t*v)*x+
    quinticE3 (4^j) (t*v))/quinticN (4^j) (t*v))) t ht]
  apply Finset.sum_congr rfl
  intro x _
  rw [quinticE2_scale _ t v htf,quinticE3_scale _ t v htf,
    quinticN_scale _ t v htf]
  congr 1
  field_simp [ht0,hn] <;> ring

/-- At fixed v, b=1/(t^2 N(v)) permutes the nonzero fixed scalars.
The inverse is the unique square root of 1/(b N(v)). -/
theorem fixed_reciprocal_square_sum (j : ℕ) (f : L → ℂ) (n : L)
    (hn : n ∈ fixedNonzero j) :
    (∑ t ∈ (fixedNonzero j : Finset L), f (1/(t^2*n)))=
      ∑ b ∈ (fixedNonzero j : Finset L), f b := by
  classical
  obtain ⟨hn0,hnf⟩ := (mem_fixedNonzero j n).mp hn
  apply Finset.sum_bij (fun t _ => 1/(t^2*n))
  · intro t ht
    obtain ⟨ht0,htf⟩ := (mem_fixedNonzero j t).mp ht
    refine (mem_fixedNonzero j _).mpr
      ⟨div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) hn0),?_⟩
    rw [div_pow,one_pow,mul_pow,fixed_nat_power _ _ _ htf,hnf]
  · intro t ht u hu h
    obtain ⟨ht0,_⟩ := (mem_fixedNonzero j t).mp ht
    obtain ⟨hu0,_⟩ := (mem_fixedNonzero j u).mp hu
    have ht' := mul_ne_zero (pow_ne_zero 2 ht0) hn0
    have hu' := mul_ne_zero (pow_ne_zero 2 hu0) hn0
    field_simp [ht',hu'] at h
    exact eq_of_square_eq_charTwo h.symm
  · intro b hb
    obtain ⟨hb0,hbf⟩ := (mem_fixedNonzero j b).mp hb
    let t := fieldSquareRoot (1/(b*n))
    have ht0 : t ≠ 0 := fieldSquareRoot_ne_zero _
      (div_ne_zero one_ne_zero (mul_ne_zero hb0 hn0))
    have htf : t^(4^j)=t := fieldSquareRoot_fixed _ _ (by
      rw [div_pow,one_pow,mul_pow,hbf,hnf])
    refine ⟨t,(mem_fixedNonzero j _).mpr ⟨ht0,htf⟩,?_⟩
    dsimp [t]
    rw [fieldSquareRoot_sq]
    field_simp [hb0,hn0] <;> ring
  · intros
    rfl

/-- A cubic-class invariant weight may be the trivial weight, either
cubic character, or an exact class indicator. Averaging over all
nonzero scalars avoids the projective quotient completely. -/
theorem traceZeroWalsh_average (ψ ν : L → ℂ) (j : ℕ)
    (hcard : Fintype.card L=(4^j)^5)
    (hν : ∀ t a : L, t ≠ 0 → ν (t^3*a)=ν a) :
    ((fixedNonzero j : Finset L).card : ℂ)*
      (∑ a ∈ (traceZeroNonzero j : Finset L),
        ν (quinticN (4^j) a)*traceZeroWalsh ψ j a)=
      ∑ v ∈ (traceZeroNonzero j : Finset L), ∑ b ∈ (fixedNonzero j : Finset L),
        ν (1/b)*traceZeroScaledWalsh ψ j v b := by
  classical
  let V : Finset L := traceZeroNonzero j
  let K0 : Finset L := fixedNonzero j
  let f : L → ℂ := fun a => ν (quinticN (4^j) a)*traceZeroWalsh ψ j a
  change (K0.card : ℂ)*(∑ a ∈ V,f a)=_
  calc
    _=∑ t ∈ K0, ∑ a ∈ V, f a := by rw [Finset.sum_const,nsmul_eq_mul]
    _=∑ t ∈ K0, ∑ v ∈ V, f (t*v) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (traceZeroNonzero_scale_sum j f t ht).symm
    _=∑ v ∈ V, ∑ t ∈ K0, f (t*v) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro v hv
      have hv0 := ((mem_traceZeroNonzero j v).mp hv).1
      have hn := quinticN_ne_zero (4^j) v hv0
      have hnfix := quinticN_fixed j v hcard
      have hnmem := (mem_fixedNonzero j (quinticN (4^j) v)).mpr ⟨hn,hnfix⟩
      calc
        _=∑ t ∈ K0, (fun b => ν (1/b)*traceZeroScaledWalsh ψ j v b)
            (1/(t^2*quinticN (4^j) v)) := by
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨ht0,htf⟩ := (mem_fixedNonzero j t).mp ht
          dsimp [f]
          rw [traceZeroWalsh_scale ψ j t v ht hv0,quinticN_scale _ t v htf,
            show t^5*quinticN (4^j) v=t^3*(t^2*quinticN (4^j) v) by ring,
            hν t _ ht0,one_div_one_div]
        _=_ := fixed_reciprocal_square_sum j (fun b => ν (1/b)*traceZeroScaledWalsh ψ j v b) _ hnmem

end TraceZeroAverage
end ApnRigidity
