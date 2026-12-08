import ApnRigidity.MellinEulerAlgebra

open scoped BigOperators Classical

namespace ApnRigidity

section SelfDualFourier
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- A multiplicative character paired with its inverse, both extended
by zero. This also covers noncubic Mellin frequencies. -/
def IsInverseCharacterPair (η ηi : K → ℂ) : Prop :=
  η 0=0 ∧ ηi 0=0 ∧
  (∀ a b, η (a*b)=η a*η b) ∧
  (∀ a b, ηi (a*b)=ηi a*ηi b) ∧
  (∀ a, a≠0 → η a*ηi a=1)

theorem inverseCharacter_scaled_gauss (η ηi ψ : K → ℂ)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hsum : (∑ x : K, ηi x)=0) (a : K) :
    (∑ x : K, ηi x*ψ (a*x))=η a*gaussSumK ηi ψ := by
  classical
  obtain ⟨hz,hzi,hm,hmi,hi⟩ := hη
  by_cases ha : a=0
  · simp [ha,hzero,hz,hsum]
  · have hb : 1/a≠0 := div_ne_zero one_ne_zero ha
    have hc : ηi (1/a)=η a := by
      have h1 : ηi 1=1 := by
        have h := hmi 1 1
        rw [one_mul] at h
        have hn : ηi 1≠0 := by
          intro h0
          have hp := hi 1 one_ne_zero
          rw [h0,mul_zero] at hp
          norm_num at hp
        apply mul_left_cancel₀ hn
        linear_combination -h
      have h : ηi a*ηi (1/a)=1 := by
        rw [← hmi,show a*(1/a)=1 by field_simp [ha],h1]
      apply mul_left_cancel₀ (show ηi a≠0 by
        intro h0
        have hp := hi a ha
        rw [h0,mul_zero] at hp
        norm_num at hp)
      rw [h,mul_comm (ηi a),hi a ha]
    calc
      _=∑ x : K, ηi ((1/a)*x)*ψ (a*((1/a)*x)) :=
        (Equiv.sum_comp (scaleEquivGC (1/a) hb) (fun x => ηi x*ψ (a*x))).symm
      _=∑ x : K, η a*(ηi x*ψ x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hmi,hc,show a*((1/a)*x)=x by field_simp [ha] <;> ring]
        ring
      _=_ := by rw [← Finset.mul_sum]; rfl

/-- Product of paired nontrivial Gauss sums. The proof uses
character orthogonality and the same additive diagonal identity
already certified for the axis moment. -/
theorem inverseCharacter_gauss_product (η ηi ψ : K → ℂ)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) (hηsum : (∑ x : K, η x)=0) :
    gaussSumK η ψ*gaussSumK ηi ψ=(Fintype.card K : ℂ) := by
  classical
  obtain ⟨hz,hzi,hm,hmi,hi⟩ := hη
  unfold gaussSumK
  have he :
      (∑ y : K, ηi y*ψ y*(∑ x : K, η x*ψ x))=
      ∑ y : K, ∑ t : K, if y=0 then 0 else η t*ψ ((t+1)*y) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y=0
    · simp [hy,hzi]
    · have hscale := Equiv.sum_comp (scaleEquivGC y hy) (fun x => η x*ψ x)
      change (∑ t : K, η (y*t)*ψ (y*t))=_ at hscale
      rw [← hscale,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [if_neg hy,hm]
      have h := hi y hy
      calc
        _=(η y*ηi y)*η t*(ψ y*ψ (y*t)) := by ring
        _=_ := by rw [h,one_mul,← hadd]; congr 1; ring
  -- Express the commuted product with the inverse character outside.
  have hswap :
      (∑ x : K, ∑ y : K, η x*ψ x*(ηi y*ψ y))=
      ∑ y : K, ηi y*ψ y*(∑ x : K, η x*ψ x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  -- Use the original product expansion instead of relying on the
  -- syntactic orientation of the sum commutation.
  have hmain :
      (∑ x : K, η x*ψ x)*(∑ y : K, ηi y*ψ y)=
        ∑ y : K, ∑ t : K, if y=0 then 0 else η t*ψ ((t+1)*y) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [hswap,he]
  have hinner : ∀ t : K,
      (∑ y : K, if y=0 then 0 else η t*ψ ((t+1)*y))=
        η t*((if t=1 then (Fintype.card K : ℂ) else 0)-1) := by
    intro t
    have hf : (∑ y : K, if y=0 then 0 else η t*ψ ((t+1)*y))=
        ∑ y ∈ Finset.univ.filter (fun y : K => y≠0), η t*ψ ((t+1)*y) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y=0 <;> simp [hy]
    rw [hf,← Finset.mul_sum,nonzero_sum_complete]
    simp only [mul_zero,hzero]
    by_cases ht : t=1
    · subst t
      simp [add_self_charTwo,hzero]
    · rw [additive_sum_zero_scaled ψ hadd hn _ (add_one_ne_zero_charTwo ht),if_neg ht]
  have h1 : η 1=1 := by
    have hm1 := hm 1 1
    rw [one_mul] at hm1
    have hne : η 1≠0 := by
      intro h
      have hp := hi 1 one_ne_zero
      rw [h,zero_mul] at hp
      norm_num at hp
    apply mul_left_cancel₀ hne
    linear_combination -hm1
  have htotal :
      (∑ y : K, ∑ t : K, if y=0 then 0 else η t*ψ ((t+1)*y))=
        (Fintype.card K : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [hinner,mul_sub,mul_one,Finset.sum_sub_distrib]
    have hzsum : (∑ t : K, η t*(if t=1 then (Fintype.card K : ℂ) else 0))=
        (Fintype.card K : ℂ) := by
      simp [mul_ite,h1]
    rw [hzsum,hηsum,sub_zero]
  -- Return to the product after the exact finite-sum computation.
  exact hmain.trans htotal

/-- In characteristic two C(d+v) factors into C(d) times the
explicit inverse refinement at v and the additive Fourier phase. -/
theorem refinementC_add_frequency (ψ ε : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (d v : K) :
    refinementC ψ ε (d+v)=refinementC ψ ε d*(ε v*ψ v)*ψ (d*v) := by
  rw [refinementC_translate ψ ε hε hzero hadd hsquare (d+v),
    refinementC_translate ψ ε hε hzero hadd hsquare d,hε.2,hadd d v]
  ring

/-- The nontrivial Mellin row identity s A = C G_eta A_dual.
The dual row is defined without invoking complex conjugation. -/
theorem refinementA_self_dual (ψ ε η ηi : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1)
    (hηsum : (∑ x : K, η x)=0) (hηisum : (∑ x : K, ηi x)=0) (d : K) :
    (Fintype.card K : ℂ)*refinementA ψ ε η d=
      (refinementC ψ ε d*gaussSumK η ψ)*
        refinementA ψ (fun x => ε x*ψ x) ηi d := by
  classical
  have he :
      (∑ v : K, ηi v*refinementC ψ ε (d+v))=
      refinementA ψ ε η d*gaussSumK ηi ψ := by
    unfold refinementC refinementA
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    calc
      _=(ε x*ψ (d*x))*(∑ v : K, ηi v*ψ (x*v)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [add_mul,hadd,mul_comm v x]
        ring
      _=_ := by
        rw [inverseCharacter_scaled_gauss η ηi ψ hη hzero hηisum x]
        ring
  have hf :
      (∑ v : K, ηi v*refinementC ψ ε (d+v))=
      refinementC ψ ε d*refinementA ψ (fun x => ε x*ψ x) ηi d := by
    unfold refinementA
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [refinementC_add_frequency ψ ε hε hzero hadd hsquare]
    ring
  have hg := inverseCharacter_gauss_product η ηi ψ hη hzero hadd hn hηsum
  rw [hf] at he
  calc
    _=(gaussSumK η ψ*gaussSumK ηi ψ)*refinementA ψ ε η d := by rw [hg]
    _=gaussSumK η ψ*(refinementA ψ ε η d*gaussSumK ηi ψ) := by ring
    _=_ := by rw [← he]; ring


noncomputable def refinementB (ψ ε η : K → ℂ) (d : K) : ℂ :=
  refinementC ψ ε d*gaussSumK η ψ

noncomputable def refinementIntensity (ψ ε η ηi : K → ℂ) (d : K) : ℂ :=
  refinementA ψ ε η d*refinementA ψ (fun x => ε x*ψ x) ηi d/
    (Fintype.card K : ℂ)

/-- The genuine row intensity satisfies A²=B X; the statement
uses only explicit finite Fourier rows and the inverse character. -/
theorem refinementIntensity_identity (ψ ε η ηi : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1)
    (hηsum : (∑ x : K, η x)=0) (hηisum : (∑ x : K, ηi x)=0) (d : K) :
    (refinementA ψ ε η d)^2=refinementB ψ ε η d*
      refinementIntensity ψ ε η ηi d := by
  have he := refinementA_self_dual ψ ε η ηi hε hη hzero hadd hsquare hn
    hηsum hηisum d
  have hs : (Fintype.card K : ℂ)≠0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  unfold refinementB refinementIntensity
  apply (mul_left_cancel₀ hs)
  field_simp [hs]
  linear_combination refinementA ψ ε η d*he

/-- The nontrivial-mode determinant cancellation of §81(2), now
expressed with the actual Fourier rows rather than arbitrary A,B,X.
The independent degree-five Euler trace identity is still needed
to identify the fifth Newton polynomial with the extension sum. -/
theorem refinement_fifth_off_diagonal (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1)
    (hηsum : (∑ x : K, η x)=0) (hηisum : (∑ x : K, ηi x)=0)
    (hχ0 : χ 0=0) (hχsum : (∑ x : K, χ x)=0) :
    (∑ d : K, ψ d*eulerPower 5 (refinementA ψ ε η d) (refinementB ψ ε η d)*
      refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*χ x) d)=
      ((Fintype.card K : ℂ)*ε 1*(gaussSumK η ψ)^2)*
      (∑ d : K, refinementA ψ ε η d*
        refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*χ x) d*
        refinementIntensity ψ ε η ηi d*(refinementIntensity ψ ε η ηi d-5)) := by
  classical
  apply eulerPower_five_cancel
  · intro d
    exact refinementIntensity_identity ψ ε η ηi hε hη hzero hadd hsquare hn
      hηsum hηisum d
  · intro d
    unfold refinementB
    rw [mul_pow,refinementC_square ψ ε hε hzero hadd hsquare hn]
    have hp : (ψ d)^2=1 := by rw [pow_two,← hadd,add_self_charTwo,hzero]
    calc
      _=(Fintype.card K : ℂ)*ε 1*(gaussSumK η ψ)^2*(ψ d)^2 := by ring
      _=_ := by rw [hp,mul_one]
  · exact refinement_off_diagonal ψ ε η ηi χ hε hzero hadd hsquare hn
      hχ0 hχsum hη.2.2.2.2

end SelfDualFourier
end ApnRigidity
