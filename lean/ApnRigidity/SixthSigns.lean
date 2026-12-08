import ApnRigidity.KernelFourier

open scoped BigOperators Classical

namespace ApnRigidity

section SixthSigns
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def pairSign (ψ : K → ℂ) (a b : K) : ℂ :=
  if a=0 then 0 else ψ (b/a^2)

theorem quadratic_card_one_add_sign (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1) (a b : K) :
    ((quadraticRoots a b).card : ℂ)=1+pairSign ψ a b := by
  by_cases ha : a=0
  · subst a
    simp [pairSign,quadratic_zero_linear_card]
  · rw [quadratic_card_character ψ hzero hadd hsquare hn a b ha,
      pairSign,if_neg ha]

def sixthB (k t : K) : K := 1+k/t
def sixthC (a t : K) : K := (t+1)*(a+t)

noncomputable def sixthConstant (χ : K → ℂ) (k : K) : ℂ :=
  ∑ t ∈ (nonzeroK : Finset K), ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
    χ (sixthB k t*b+sixthC a t)

noncomputable def sixthSingleLeft (χ ψ : K → ℂ) (k : K) : ℂ :=
  ∑ t ∈ (nonzeroK : Finset K), ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
    pairSign ψ a b*χ (sixthB k t*b+sixthC a t)

noncomputable def sixthSingleRight (χ ψ : K → ℂ) (k : K) : ℂ :=
  ∑ t ∈ (nonzeroK : Finset K), ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
    pairSign ψ (a+t+1) (k*b/t)*χ (sixthB k t*b+sixthC a t)

noncomputable def sixthDouble (χ ψ : K → ℂ) (k : K) : ℂ :=
  ∑ t ∈ (nonzeroK : Finset K), ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
    pairSign ψ a b*pairSign ψ (a+t+1) (k*b/t)*
      χ (sixthB k t*b+sixthC a t)

/-- A nonzero scalar followed by a translation has zero complete
cubic character sum. The zero scalar case follows from chi(0)=0
only when the translation is zero. -/
theorem affine_character_sum_zero (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) (A B : K) (hA : A≠0) :
    (∑ x : K, χ (A*x+B))=0 := by
  obtain ⟨c,hc,hnc⟩ := hn
  let e : K ≃ K := (scaleEquivGC A hA).trans (translationEquivOC B)
  have he := Equiv.sum_comp e χ
  change (∑ x : K, χ (A*x+B))=_ at he
  rw [he,multiplicative_sum_zero χ hmul c hc hnc]

/-- The constant-constant contribution vanishes identically.
At t=1, complete the multiplicative b-sum instead of the a-sum. -/
theorem sixthConstant_zero (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) (k : K) :
    sixthConstant χ k=0 := by
  classical
  unfold sixthConstant
  apply Finset.sum_eq_zero
  intro t ht
  by_cases ht1 : t=1
  · subst t
    simp only [sixthC,add_self_charTwo,zero_mul,add_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hB : sixthB k 1=0
    · simp [hB,hχ0]
    · have he := affine_character_sum_zero χ hmul hn (sixthB k 1) 0 hB
      simp only [add_zero] at he
      unfold nonzeroK
      rw [nonzero_sum_complete,he,mul_zero,hχ0,sub_zero]
  · apply Finset.sum_eq_zero
    intro b _
    have ht' : t+1≠0 := add_one_ne_zero_charTwo ht1
    have he := affine_character_sum_zero χ hmul hn (t+1)
      (sixthB k t*b+(t+1)*t) ht'
    calc
      _=∑ a : K, χ ((t+1)*a+(sixthB k t*b+(t+1)*t)) := by
        apply Finset.sum_congr rfl
        intro a _
        unfold sixthC
        congr 1
        ring
      _=_ := he

/-- Complete affine Gauss transform. This includes F=0 by the
zero-extended cubic character, and B=0 by additive orthogonality. -/
theorem affine_cubic_gauss (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψn : ∃ t, ψ t≠1) (B C F : K) :
    (∑ b : K, χ (B*b+C)*ψ (F*b))=
      if B=0 then χ C*(if F=0 then (Fintype.card K : ℂ) else 0)
      else gaussSumK χ ψ*(χ (F/B))^2*ψ (F*C/B) := by
  classical
  by_cases hB : B=0
  · subst B
    simp only [if_pos rfl,zero_mul,zero_add,← Finset.mul_sum]
    congr 1
    calc
      _=∑ b : K, ψ (b*F) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_comm]
      _=_ := additive_sum_diagonal ψ hzero hadd hψn F
  · rw [if_neg hB]
    let e : K ≃ K := (translationEquivOC C).trans
      (scaleEquivGC (1/B) (div_ne_zero one_ne_zero hB))
    have he := Equiv.sum_comp e (fun b : K => χ (B*b+C)*ψ (F*b))
    change (∑ z : K, χ (B*((1/B)*(z+C))+C)*ψ (F*((1/B)*(z+C))))=_ at he
    rw [← he]
    have hterm (z : K) : χ (B*((1/B)*(z+C))+C)*ψ (F*((1/B)*(z+C)))=
        ψ (F*C/B)*(χ z*ψ ((F/B)*z)) := by
      have h1 : B*((1/B)*(z+C))+C=z := by
        rw [show B*((1/B)*(z+C))=z+C by field_simp [hB] <;> ring,
          add_assoc,add_self_charTwo,add_zero]
      have h2 : F*((1/B)*(z+C))=(F/B)*z+F*C/B := by ring
      rw [h1,h2,hadd]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum,gaussSum_scaled χ ψ hχ0 hmul hcube hn hzero]
    ring

/-- Cubic Gauss transform of a quadratic-plus-linear phase.
The square root is eliminated from the final statement. -/
theorem cubic_quadratic_phase_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (A C : K) :
    (∑ x : K, χ x*ψ (A*x+C*x^2))=gaussSumK χ ψ*χ (A^2+C) := by
  obtain ⟨c,hc⟩ := square_surjective_charTwo C
  change c^2=C at hc
  have he : ∀ x : K, ψ (A*x+C*x^2)=ψ ((A+c)*x) := by
    intro x
    rw [← hc,← mul_pow,hadd,hsquare,← hadd,add_mul]
  simp_rw [he]
  rw [gaussSum_scaled χ ψ hχ0 hmul hcube hn hzero]
  have h : (A+c)^2=A^2+C := by rw [square_add_charTwo,hc]
  rw [← h,pow_two (A+c),hmul]
  ring

/-- The missing b=0 boundary of a single sign is the negative
of the character at the removed a=0 term. This holds also d=0. -/
theorem sixth_single_boundary (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) (d c : K) :
    (∑ a ∈ (nonzeroK : Finset K), χ (d*(a+c)))= -χ (d*c) := by
  classical
  by_cases hd : d=0
  · simp [hd,hχ0]
  · have h := affine_character_sum_zero χ hmul hn d (d*c) hd
    unfold nonzeroK
    rw [nonzero_sum_complete]
    simp_rw [mul_add d] 
    simp only [mul_zero,zero_add] 
    rw [h,zero_sub]

/-- General completed one-sign integral. It is applicable to
both normalized pairs, with different affine constants c. -/
theorem sixth_single_complete (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (B d c : K) :
    (∑ a ∈ (nonzeroK : Finset K), ∑ b : K,
      χ (B*b+d*(a+c))*ψ (b/a^2))=
      if B=0 then 0 else (Fintype.card K : ℂ)*χ (d^2/B+d*c) := by
  classical
  let S : Finset K := nonzeroK
  have he : (∑ a ∈ S, ∑ b : K, χ (B*b+d*(a+c))*ψ (b/a^2))=
      ∑ a ∈ S, if B=0 then 0 else
        gaussSumK χ ψ*(χ (1/a^2/B))^2*ψ ((1/a^2)*d*(a+c)/B) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha0 := (Finset.mem_filter.mp ha).2
    have hf : (∑ b : K, χ (B*b+d*(a+c))*ψ (b/a^2))=
        ∑ b : K, χ (B*b+d*(a+c))*ψ ((1/a^2)*b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show b/a^2=(1/a^2)*b by ring]
    rw [hf,affine_cubic_gauss χ ψ hχ0 hmul hcube hn hzero hadd hψn]
    by_cases hB : B=0
    · simp [hB,ha0]
    · rw [if_neg hB,if_neg hB]
      congr 2
      ring
  change (∑ a ∈ S, ∑ b : K, χ (B*b+d*(a+c))*ψ (b/a^2))=_
  rw [he]
  by_cases hB : B=0
  · simp [hB]
  · simp only [if_neg hB]
    have hchar (a : K) :
        (χ (1/a^2/B))^2=χ B*(χ (1/a)) := by
      have hdiv : χ (1/B)=(χ B)^2 := by
        rw [cubic_character_div χ hχ0 hmul hcube,cubic_character_one χ hcube,one_mul]
      calc
        _=(χ ((1/a)^2)*χ (1/B))^2 := by
          rw [show 1/a^2/B=(1/a)^2*(1/B) by ring,hmul]
        _=(χ (1/a))^4*(χ B)^4 := by
          rw [pow_two (1/a),hmul,hdiv]
          ring
        _=_ := by
          rw [character_four_eq χ hχ0 hmul hcube (1/a),
            character_four_eq χ hχ0 hmul hcube B]
          ring
    have hp (a : K) (ha : a≠0) :
        (1/a^2)*d*(a+c)/B=(d/B)*(1/a)+(d*c/B)*(1/a)^2 := by
      field_simp [ha] <;> ring
    have hsum : (∑ a ∈ S, gaussSumK χ ψ*(χ (1/a^2/B))^2*
      ψ ((1/a^2)*d*(a+c)/B))=
        (gaussSumK χ ψ*χ B)*
          (∑ a ∈ S, χ (1/a)*ψ ((d/B)*(1/a)+(d*c/B)*(1/a)^2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hchar,hp a (Finset.mem_filter.mp ha).2]
      ring
    rw [hsum]
    unfold S nonzeroK
    rw [reciprocal_nonzero_sum (fun x : K => χ x*ψ ((d/B)*x+(d*c/B)*x^2)),
      nonzero_sum_complete,cubic_quadratic_phase_sum χ ψ hχ0 hmul hcube hn
        hzero hadd hsquare]
    simp only [hχ0,zero_mul,sub_zero]
    have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
    calc
      _=(gaussSumK χ ψ)^2*(χ B*χ ((d/B)^2+d*c/B)) := by ring
      _=_ := by
        rw [hg,← hmul]
        congr 2
        field_simp [hB] <;> ring

/-- Removal of b=0 gives the exact +chi(dc) correction. -/
theorem sixth_single_integral (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (B d c : K) :
    (∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
      pairSign ψ a b*χ (B*b+d*(a+c)))=
      (if B=0 then 0 else (Fintype.card K : ℂ)*χ (d^2/B+d*c))+χ (d*c) := by
  classical
  let S : Finset K := nonzeroK
  have hswap : (∑ b ∈ S, ∑ a : K, pairSign ψ a b*χ (B*b+d*(a+c)))=
      ∑ a ∈ S, ∑ b ∈ S, χ (B*b+d*(a+c))*ψ (b/a^2) := by
    calc
      _=∑ b ∈ S, ∑ a ∈ S, χ (B*b+d*(a+c))*ψ (b/a^2) := by
        apply Finset.sum_congr rfl
        intro b _
        unfold S nonzeroK
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a=0 <;> simp [h,pairSign,mul_comm]
      _=_ := Finset.sum_comm
  change (∑ b ∈ S, ∑ a : K, pairSign ψ a b*χ (B*b+d*(a+c)))=_
  rw [hswap]
  have hcut : (∑ a ∈ S, ∑ b ∈ S, χ (B*b+d*(a+c))*ψ (b/a^2))=
      (∑ a ∈ S, ∑ b : K, χ (B*b+d*(a+c))*ψ (b/a^2))-
        ∑ a ∈ S, χ (d*(a+c)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold S nonzeroK
    rw [nonzero_sum_complete]
    simp [hzero]
  rw [hcut,sixth_single_complete χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    sixth_single_boundary χ hχ0 hmul hn]
  ring

end SixthSigns
end ApnRigidity


namespace ApnRigidity

section SingleSigns
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem scale_nonzero_sum_sixth (f : K → ℂ) (c : K) (hc : c≠0) :
    (∑ x ∈ (nonzeroK : Finset K), f (c*x))=
      ∑ x ∈ (nonzeroK : Finset K), f x := by
  classical
  unfold nonzeroK
  rw [nonzero_sum_complete,nonzero_sum_complete,mul_zero]
  have he := Equiv.sum_comp (scaleEquivGC c hc) f
  change (∑ x : K, f (c*x))=_ at he
  rw [he]

theorem sixthB_zero_iff (k t : K) (ht : t≠0) :
    sixthB k t=0 ↔ t=k := by
  unfold sixthB
  have he : (1+k/t)*t=t+k := by
    field_simp [ht] <;> ring
  constructor
  · intro h
    rw [h,zero_mul] at he
    by_contra hn
    exact add_ne_zero_of_ne_charTwo hn he.symm
  · rintro rfl
    rw [div_self ht,add_self_charTwo]

theorem sixth_kernel_ratio (k t : K) (ht : t≠0) :
    (t+1)*(1+k)/sixthB k t=(1+k)*(t*(t+1)/(t+k)) := by
  by_cases h : t+k=0
  · have he : t=k := by
      by_contra hn
      exact add_ne_zero_of_ne_charTwo hn h
    subst k
    simp [sixthB,div_self ht,add_self_charTwo]
  · have hB : sixthB k t≠0 := by
      intro hz
      have ht' := (sixthB_zero_iff k t ht).mp hz
      exact h (by rw [ht',add_self_charTwo])
    have hB' : sixthB k t=(t+k)/t := by
      unfold sixthB
      field_simp [ht] <;> ring
    rw [hB']
    field_simp [ht,h] <;> ring

/-- All the repeated ordinary one-sign terms sum to F1(k).
The missing t=k term is automatically zero. -/
theorem sixth_kernel_sum (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b) (k : K) :
    (∑ t ∈ (nonzeroK : Finset K), χ ((t+1)*(1+k)/sixthB k t))=
      χ (1+k)*kernelJ χ k := by
  classical
  have he : (∑ t ∈ (nonzeroK : Finset K), χ ((t+1)*(1+k)/sixthB k t))=
      χ (1+k)*(∑ t ∈ (nonzeroK : Finset K), χ (t*(t+1)/(t+k))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [sixth_kernel_ratio k t (Finset.mem_filter.mp ht).2,hmul]
  rw [he,kernelJ_complete χ hχ0]
  unfold nonzeroK
  rw [nonzero_sum_complete]
  simp [hχ0]

theorem sixth_left_argument (k t : K) (ht : t≠0) (hB : sixthB k t≠0) :
    (t+1)^2/sixthB k t+(t+1)*t=(t+1)*(1+k)/sixthB k t := by
  apply mul_right_cancel₀ hB
  rw [add_mul,div_mul_cancel₀ _ hB,div_mul_cancel₀ _ hB]
  unfold sixthB
  have ht2 : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  field_simp [ht]
  have hthree : (3 : K)=1 := by
    calc
      (3 : K)=2+1 := by norm_num
      _=1 := by rw [ht2,zero_add]
  ring_nf <;> simp [ht2,hthree]

theorem sixth_right_argument (k t : K) (hk : k≠0) (ht : t≠0)
    (hB : sixthB k t≠0) :
    (t+1)^2/((t+k)/k)+(t+1)*1=(t+1)*(1+k)/sixthB k t := by
  have htk : t+k≠0 := by
    intro h
    have he : t=k := by
      by_contra hne
      exact add_ne_zero_of_ne_charTwo hne h
    exact hB ((sixthB_zero_iff k t ht).mpr he)
  have he : sixthB k t=(t+k)/t := by
    unfold sixthB
    field_simp [ht] <;> ring
  rw [he]
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  field_simp [hk,ht,htk]
  have hthree : (3 : K)=1 := by
    calc
      (3 : K)=2+1 := by norm_num
      _=1 := by rw [htwo,zero_add]
  ring_nf <;> simp [htwo,hthree]

theorem sixth_boundary_left_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) :
    (∑ t ∈ (nonzeroK : Finset K), χ ((t+1)*t))=gaussSumK χ ψ := by
  classical
  have he : (∑ t ∈ (nonzeroK : Finset K), χ ((t+1)*t))=
      ∑ t ∈ (puncturedK : Finset K), χ (t*(t+1)) := by
    have hcut : (∑ t ∈ (nonzeroK : Finset K), χ ((t+1)*t))=
        ∑ t ∈ (puncturedK : Finset K), χ ((t+1)*t) := by
      symm
      apply Finset.sum_subset
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2.1⟩
      · intro t ht hnot
        have h1 : t=1 := by
          by_contra ht1
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2,ht1⟩)
        simp [h1,add_self_charTwo,hχ0]
    rw [hcut]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
  rw [he,punctured_jacobi_sum χ ψ hχ0 hmul hn hzero hadd hsquare hψn]

theorem sixth_boundary_right_sum (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1) :
    (∑ t ∈ (nonzeroK : Finset K), χ (t+1))= -1 := by
  classical
  unfold nonzeroK
  rw [nonzero_sum_complete]
  have he := affine_character_sum_zero χ hmul hn 1 1 (one_ne_zero : (1 : K)≠0)
  simp only [one_mul] at he
  rw [he,zero_add,cubic_character_one χ hcube,zero_sub]

theorem sixthSingleLeft_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1) (k : K) :
    sixthSingleLeft χ ψ k=(Fintype.card K : ℂ)*χ (1+k)*kernelJ χ k+
      gaussSumK χ ψ := by
  classical
  let S : Finset K := nonzeroK
  let s : ℂ := Fintype.card K
  unfold sixthSingleLeft sixthC
  have he : (∑ t ∈ S, ∑ b ∈ S, ∑ a : K,
      pairSign ψ a b*χ (sixthB k t*b+(t+1)*(a+t)))=
      ∑ t ∈ S, (s*χ ((t+1)*(1+k)/sixthB k t)+χ ((t+1)*t)) := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht0 := (Finset.mem_filter.mp ht).2
    rw [sixth_single_integral χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn]
    by_cases hB : sixthB k t=0
    · simp [hB,hχ0]
    · rw [if_neg hB,sixth_left_argument k t ht0 hB]
  change (∑ t ∈ S, ∑ b ∈ S, ∑ a : K,
      pairSign ψ a b*χ (sixthB k t*b+(t+1)*(a+t)))=_
  rw [he,Finset.sum_add_distrib,← Finset.mul_sum,sixth_kernel_sum χ hχ0 hmul,
    sixth_boundary_left_sum χ ψ hχ0 hmul hn hzero hadd hsquare hψn]
  ring

/-- The second sign is the same affine Gauss integral after
a'=a+t+1 and b'=kb/t. Both substitutions are bijections on
their respective full and nonzero domains. -/
theorem sixthSingleRight_reindex (χ ψ : K → ℂ) (k t : K) (hk : k≠0) (ht : t≠0) :
    (∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
      pairSign ψ (a+t+1) (k*b/t)*χ (sixthB k t*b+sixthC a t))=
      ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
        pairSign ψ a b*χ (((t+k)/k)*b+(t+1)*(a+1)) := by
  classical
  let S : Finset K := nonzeroK
  let f : K → ℂ := fun b => ∑ a : K,
    pairSign ψ (a+t+1) (k*b/t)*χ (sixthB k t*b+sixthC a t)
  change (∑ b ∈ S, f b)=_
  rw [← scale_nonzero_sum_sixth f (t/k) (div_ne_zero ht hk)]
  apply Finset.sum_congr rfl
  intro b _
  unfold f
  let g : K → ℂ := fun a =>
    pairSign ψ (a+t+1) (k*(t/k*b)/t)*χ (sixthB k t*(t/k*b)+sixthC a t)
  change (∑ a : K, g a)=_
  rw [← Equiv.sum_comp (translationEquivOC (t+1)) g]
  apply Finset.sum_congr rfl
  intro a _
  unfold g
  change pairSign ψ (a+(t+1)+t+1) (k*(t/k*b)/t)*χ (sixthB k t*(t/k*b)+sixthC (a+(t+1)) t)=_
  have ha : a+(t+1)+t+1=a := by
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    ring_nf <;> simp [htwo]
  have ha' : a+(t+1)+t=a+1 := by
    have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
    ring_nf <;> simp [htwo]
  have hb : k*(t/k*b)/t=b := by field_simp [ht,hk] <;> ring
  have hB : sixthB k t*(t/k*b)=((t+k)/k)*b := by
    unfold sixthB
    field_simp [ht,hk] <;> ring
  rw [ha,hb,hB,sixthC,ha']

theorem sixthSingleRight_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (k : K) (hk : k≠0) :
    sixthSingleRight χ ψ k=(Fintype.card K : ℂ)*χ (1+k)*kernelJ χ k-1 := by
  classical
  let S : Finset K := nonzeroK
  let s : ℂ := Fintype.card K
  unfold sixthSingleRight
  have he : (∑ t ∈ S, ∑ b ∈ S, ∑ a : K,
      pairSign ψ (a+t+1) (k*b/t)*χ (sixthB k t*b+sixthC a t))=
      ∑ t ∈ S, (s*χ ((t+1)*(1+k)/sixthB k t)+χ (t+1)) := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht0 := (Finset.mem_filter.mp ht).2
    rw [sixthSingleRight_reindex χ ψ k t hk ht0,
      sixth_single_integral χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
      mul_one]
    by_cases hB : sixthB k t=0
    · have htk := (sixthB_zero_iff k t ht0).mp hB
      subst k
      simp [sixthB,div_self ht0,add_self_charTwo,hχ0]
    · have htk : t+k≠0 := by
        intro h
        have h' : t=k := by
          by_contra hne
          exact add_ne_zero_of_ne_charTwo hne h
        exact hB ((sixthB_zero_iff k t ht0).mpr h')
      rw [if_neg (div_ne_zero htk hk)]
      have ha := sixth_right_argument k t hk ht0 hB
      rw [mul_one] at ha
      rw [ha]
  change (∑ t ∈ S, ∑ b ∈ S, ∑ a : K,
    pairSign ψ (a+t+1) (k*b/t)*χ (sixthB k t*b+sixthC a t))=_
  rw [he,Finset.sum_add_distrib,← Finset.mul_sum,sixth_kernel_sum χ hχ0 hmul,
    sixth_boundary_right_sum χ hχ0 hmul hcube hn]
  ring

end SingleSigns
end ApnRigidity
