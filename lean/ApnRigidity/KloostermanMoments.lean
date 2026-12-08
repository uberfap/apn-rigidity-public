import ApnRigidity.MellinEulerAlgebra
import ApnRigidity.PolynomialBoundary

open scoped BigOperators Classical

namespace ApnRigidity

section KloostermanMoments
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def reciprocalPhase (ψ : K → ℂ) (x : K) : ℂ :=
  if x=0 then 0 else ψ (1/x)

theorem ordinaryKl_additiveFourier (ψ : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) (k : K) :
    ordinaryKl ψ k=∑ x : K, reciprocalPhase ψ x*ψ (k*x) := by
  classical
  unfold ordinaryKl
  conv_lhs => rw [← reciprocal_nonzero_sum (fun x : K => ψ (x+k/x))]
  have he : (∑ x ∈ Finset.univ.filter (fun x : K => x≠0),
      ψ (1/x+k/(1/x)))=
      ∑ x ∈ Finset.univ.filter (fun x : K => x≠0), reciprocalPhase ψ x*ψ (k*x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    have hh : k/(1/x)=k*x := by field_simp [hx0]
    rw [hh,hadd]
    simp [reciprocalPhase,hx0]
  rw [he,nonzero_sum_complete]
  simp [reciprocalPhase]

/-- Additive Fourier third moment for any finite weight, with the
zero-sum condition imposed exactly rather than via an estimate. -/
theorem additive_fourier_cube (ψ f : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    (∑ k : K, (∑ x : K, f x*ψ (k*x))^3)=
      (Fintype.card K : ℂ)*(∑ x : K, ∑ y : K, f x*f y*f (x+y)) := by
  classical
  simp_rw [cube_sum_expansion]
  rw [Finset.sum_comm]
  have he :
      (∑ x : K, ∑ k : K, ∑ y : K, ∑ z : K,
        f x*ψ (k*x)*(f y*ψ (k*y))*(f z*ψ (k*z)))=
      ∑ x : K, ∑ y : K, ∑ z : K, ∑ k : K,
        f x*ψ (k*x)*(f y*ψ (k*y))*(f z*ψ (k*z)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  rw [he]
  have hinner : ∀ x y z : K,
      (∑ k : K, f x*ψ (k*x)*(f y*ψ (k*y))*(f z*ψ (k*z)))=
      (if z=x+y then (Fintype.card K : ℂ) else 0)*(f x*f y*f z) := by
    intro x y z
    calc
      _=∑ k : K, ψ (k*(x+y+z))*(f x*f y*f z) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_add,mul_add,hadd,hadd]
        ring
      _=_ := by
        rw [← Finset.sum_mul,additive_sum_diagonal ψ hzero hadd hn]
        have h : x+y+z=0 ↔ z=x+y := by
          constructor
          · intro hh
            by_contra hne
            exact add_ne_zero_of_ne_charTwo hne (by simpa only [add_comm z (x+y)] using hh)
          · rintro rfl
            exact add_self_charTwo _
        rw [h]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_mul]

/-- Normalize the reciprocal phase triple by the nonzero sum of
the first two arguments. This eliminates the need for a separate
convolution identity in the cubic Kloosterman moment. -/
theorem reciprocalPhase_triple (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) (ω : K) (hω : ω^2+ω+1=0) :
    (∑ x : K, ∑ y : K, reciprocalPhase ψ x*reciprocalPhase ψ y*
      reciprocalPhase ψ (x+y))=(Fintype.card K : ℂ)+2 := by
  classical
  let f := reciprocalPhase ψ
  let S : Finset K := Finset.univ.filter (fun v : K => v≠0 ∧ v≠1)
  have he :
      (∑ x : K, ∑ y : K, f x*f y*f (x+y))=
      ∑ t : K, ∑ x : K, f x*f (t+x)*f t := by
    calc
      _=∑ x : K, ∑ t : K, f x*f (t+x)*f t := by
        apply Finset.sum_congr rfl
        intro x _
        have hh := Equiv.sum_comp (translationEquivOC x)
          (fun y : K => f x*f y*f (x+y))
        change (∑ t : K, f x*f (t+x)*f (x+(t+x)))=_ at hh
        have hsum : ∀ t : K, x+(t+x)=t := by
          intro t
          rw [add_comm t x,← add_assoc,add_self_charTwo,zero_add]
        simp_rw [hsum] at hh
        exact hh.symm
      _=_ := Finset.sum_comm
  have ht : ∀ t : K,
      (∑ x : K, f x*f (t+x)*f t)=
      if t=0 then 0 else ∑ v ∈ S, ψ ((1+1/v+1/(1+v))/t) := by
    intro t
    by_cases ht0 : t=0
    · simp [ht0,f,reciprocalPhase]
    · rw [if_neg ht0]
      have hscale := Equiv.sum_comp (scaleEquivGC t ht0)
        (fun x : K => f x*f (t+x)*f t)
      change (∑ v : K, f (t*v)*f (t+t*v)*f t)=_ at hscale
      rw [← hscale]
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v=0
      · simp [hv,f,reciprocalPhase]
      · by_cases hv1 : v=1
        · simp [hv1,f,reciprocalPhase,add_self_charTwo]
        · have hv' : 1+v≠0 := by
            simpa only [add_comm] using add_one_ne_zero_charTwo hv1
          have ht' : t+t*v≠0 := by
            rw [show t+t*v=t*(1+v) by ring]
            exact mul_ne_zero ht0 hv'
          simp only [if_neg hv,if_neg hv1,hv,hv1,not_false_eq_true,true_and,if_true,f,reciprocalPhase,
            if_neg (mul_ne_zero ht0 hv),if_neg ht',if_neg ht0,if_pos (show v≠0 ∧ v≠1 from ⟨hv,hv1⟩)]
          rw [← hadd,← hadd]
          congr 1
          field_simp [ht0,hv,hv'] <;> ring
  change (∑ x : K, ∑ y : K, f x*f y*f (x+y))=_
  rw [he]
  simp_rw [ht]
  have hf :
      (∑ t : K, if t=0 then 0 else ∑ v ∈ S, ψ ((1+1/v+1/(1+v))/t))=
      ∑ t ∈ Finset.univ.filter (fun t : K => t≠0),
        ∑ v ∈ S, ψ ((1+1/v+1/(1+v))/t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t=0 <;> simp [h]
  rw [hf,Finset.sum_comm]
  have hi : ∀ v ∈ S,
      (∑ t ∈ Finset.univ.filter (fun t : K => t≠0), ψ ((1+1/v+1/(1+v))/t))=
      (if v^2+v=1 then (Fintype.card K : ℂ) else 0)-1 := by
    intro v hv
    obtain ⟨hv0,hv1⟩ := (Finset.mem_filter.mp hv).2
    have hv' : 1+v≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hv1
    let a : K := 1+1/v+1/(1+v)
    have hzeroa : a=0 ↔ v^2+v=1 := by
      have hh : a*(v*(1+v))=v^2+v+1 := by
        dsimp [a]
        have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
        field_simp [hv0,hv']
        linear_combination v*htwo
      have hb : (v^2+v+1=0) ↔ v^2+v=1 := by
        constructor
        · intro h
          have hh' := congrArg (fun x : K => x+1) h
          simpa only [add_assoc,add_self_charTwo,add_zero,zero_add] using hh'
        · intro h
          rw [h,add_self_charTwo]
      rw [← hb,← hh,mul_eq_zero,or_iff_left (mul_ne_zero hv0 hv')]
    change (∑ t ∈ Finset.univ.filter (fun t : K => t≠0), ψ (a/t))=_
    have hr := reciprocal_nonzero_sum (fun t : K => ψ (a*t))
    have hr' :
        (∑ t ∈ Finset.univ.filter (fun t : K => t≠0), ψ (a/t))=
        ∑ t ∈ Finset.univ.filter (fun t : K => t≠0), ψ (a*t) := by
      calc
        _=∑ t ∈ Finset.univ.filter (fun t : K => t≠0), ψ (a*(1/t)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [div_eq_mul_inv,one_div]
        _=_ := hr
    rw [hr',nonzero_sum_complete,mul_zero,hzero]
    have hh : (∑ t : K, ψ (a*t))=∑ t : K, ψ (t*a) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_comm]
    rw [hh,additive_sum_diagonal ψ hzero hadd hn,hzeroa]
  rw [Finset.sum_congr rfl hi,Finset.sum_sub_distrib]
  have hroots : S.filter (fun v => v^2+v=1)=quadraticRoots (1 : K) 1 := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,S,mem_quadraticRoots,one_mul]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_,?_⟩,h⟩
      · intro hz
        subst v
        simp at h
      · intro hz
        subst v
        simp [add_self_charTwo] at h
  rw [← Finset.sum_filter,hroots,Finset.sum_const,as_one_card ω hω,nsmul_eq_mul]
  have hcard : (S.card : ℂ)=(Fintype.card K : ℂ)-2 := by
    have h := sum_remove_zero_one (fun _ : K => (1 : ℂ))
    have he : (S.card : ℂ)=(Fintype.card K : ℂ)-1-1 := by simpa [S] using h
    rw [he]
    ring
  rw [Finset.sum_const,nsmul_eq_mul,hcard]
  push_cast
  ring

theorem ordinaryKl_cube_sum (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) (ω : K) (hω : ω^2+ω+1=0) :
    (∑ k : K, (ordinaryKl ψ k)^3)=
      (Fintype.card K : ℂ)*((Fintype.card K : ℂ)+2) := by
  simp_rw [ordinaryKl_additiveFourier ψ hadd]
  rw [additive_fourier_cube ψ (reciprocalPhase ψ) hzero hadd hn,
    reciprocalPhase_triple ψ hzero hadd hn ω hω]

theorem ordinaryKl_zero_value (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    ordinaryKl ψ 0= -1 := by
  unfold ordinaryKl
  simp only [zero_div,add_zero]
  rw [nonzero_sum_complete,hzero]
  have h : (∑ x : K, ψ x)=0 := by
    simpa only [one_mul] using additive_sum_zero_scaled ψ hadd hn 1 one_ne_zero
  rw [h,zero_sub]

/-- The trivial Mellin coefficient of H is (s-1)^2. -/
theorem ordinaryKl_discrepancy_nonzero_sum (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) (ω : K) (hω : ω^2+ω+1=0) :
    (∑ k ∈ Finset.univ.filter (fun k : K => k≠0),
      ((ordinaryKl ψ k)^3-4*(Fintype.card K : ℂ)*ordinaryKl ψ k))=
      ((Fintype.card K : ℂ)-1)^2 := by
  classical
  let S : Finset K := Finset.univ.filter (fun k : K => k≠0)
  let c : ℂ := 4*(Fintype.card K : ℂ)
  have he : (∑ k ∈ S, ((ordinaryKl ψ k)^3-c*ordinaryKl ψ k))=
      (∑ k ∈ S, (ordinaryKl ψ k)^3)-c*(∑ k ∈ S, ordinaryKl ψ k) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  change (∑ k ∈ S, ((ordinaryKl ψ k)^3-c*ordinaryKl ψ k))=_
  rw [he]
  unfold S c
  rw [nonzero_sum_complete (fun k : K => (ordinaryKl ψ k)^3),
    ordinaryKl_cube_sum ψ hzero hadd hn ω hω,
    ordinaryKl_zero_value ψ hzero hadd hn,
    ordinaryKl_nonzero_sum ψ hzero hadd hn]
  ring

end KloostermanMoments
end ApnRigidity
