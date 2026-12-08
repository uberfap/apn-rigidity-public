import ApnRigidity.CorrelationExpansion

open scoped BigOperators Classical

namespace ApnRigidity

section CorrelationDiagonal
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def offDiagonalC (χ ψ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ u : K, ∑ v ∈ (nonzeroK : Finset K),
    ∑ r ∈ (puncturedK : Finset K),
      χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
        ψ ((pKernel w+phiKernel w/v)*u)

noncomputable def diagonalC (χ ψ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ v ∈ (nonzeroK : Finset K), ∑ u : K,
    χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u)

/-- The r=0 summand is zero; r=1 simplifies to a single cubic
character of u. This splits the exact expanded correlation. -/
theorem expandedC_split (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) :
    expandedC χ ψ=offDiagonalC χ ψ+diagonalC χ ψ := by
  classical
  unfold expandedC offDiagonalC diagonalC
  have he : ∀ w u v : K,
      (∑ r : K, χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
        ψ ((pKernel w+phiKernel w/v)*u))=
      (∑ r ∈ (puncturedK : Finset K),
        χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
        ψ ((pKernel w+phiKernel w/v)*u))+
        χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u) := by
    intro w u v
    let f : K → ℂ := fun r => χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*
      (χ (r+u+1))^2*ψ ((pKernel w+phiKernel w/v)*u)
    have h := sum_remove_zero_one f
    change (∑ r ∈ (puncturedK : Finset K), f r)=(∑ r : K, f r)-f 0-f 1 at h
    have h0 : f 0=0 := by simp [f,hχ0]
    have h1 : f 1=χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u) := by
      have hv : (1+v)*1+1=v := by
        rw [mul_one,add_comm 1 v,add_assoc,add_self_charTwo,add_zero]
      have hu : 1+u+1=u := by rw [add_comm 1 u,add_assoc,add_self_charTwo,add_zero]
      dsimp [f]
      rw [hv,hu,cubic_character_one χ hcube,mul_one]
      calc
        _ = χ w*χ v*(χ u)^4*ψ ((pKernel w+phiKernel w/v)*u) := by ring
        _ = _ := by rw [character_four_eq χ hχ0 hmul hcube]
    rw [h0,h1,sub_zero] at h
    change (∑ r : K, f r)=_
    linear_combination -h
  simp_rw [he,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  exact Finset.sum_comm

theorem diagonal_v_weight (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) (w v : K) (hv : v ≠ 0) :
    χ v*(χ (pKernel w+phiKernel w/v))^2 =
      (χ (pKernel w))^2*(χ (v*(v+w^2)))^2 := by
  have he : pKernel w+phiKernel w/v=pKernel w*((v+w^2)/v) := by
    rw [phiKernel_mul_p]
    field_simp [hv] <;> ring
  rw [he,hmul (pKernel w) ((v+w^2)/v),
    cubic_character_div χ hχ0 hmul hcube,hmul v (v+w^2)]
  have h3 := character_value_cube χ hmul hcube v hv
  calc
    _ = (χ (pKernel w))^2*(χ (v+w^2))^2*(χ v)^5 := by ring
    _ = _ := by linear_combination (χ (pKernel w))^2*(χ (v+w^2))^2*(χ v)^2*h3

theorem scaled_square_jacobi (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (a : K) (ha : a ≠ 0) :
    (∑ v : K, (χ (v*(v+a)))^2)=
      (χ (a^2))^2*gaussSumK χ ψ := by
  classical
  let f : K → ℂ := fun x => (χ x)^2
  have hf : ∀ x y, f (x*y)=f x*f y := by
    intro x y
    change (χ (x*y))^2=(χ x)^2*(χ y)^2
    rw [hmul,mul_pow]
  have hn : ∃ c : K, c ≠ 0 ∧ f c ≠ 1 := by
    obtain ⟨c,hc,hn⟩ := hχnontrivial
    refine ⟨c,hc,?_⟩
    intro h
    change (χ c)^2=1 at h
    apply hn
    have h3 := character_value_cube χ hmul hcube c hc
    linear_combination h3-χ c*h
  calc
    _ = ∑ z : K, (χ ((a*z)*(a*z+a)))^2 :=
      (Equiv.sum_comp (scaleEquivGC a ha) (fun v : K => (χ (v*(v+a)))^2)).symm
    _ = ∑ z : K, (χ (a^2))^2*f (z^2+z) := by
      apply Finset.sum_congr rfl
      intro z _
      have h : (a*z)*(a*z+a)=a^2*(z^2+z) := by ring
      rw [h,hmul,mul_pow]
    _ = _ := by
      rw [← Finset.mul_sum,artinSchreier_character_gauss f ψ hf hn hzero hadd hsquare
        hψnontrivial]
      change (χ (a^2))^2*gaussSumK (fun x => (χ x)^2) ψ=_
      rw [gaussSum_square_character χ ψ hmul hsquare]

theorem diagonalC_slice (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (w : K) (hw : w ≠ 0) :
    (∑ v ∈ (nonzeroK : Finset K), ∑ u : K,
      χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u))=
      (Fintype.card K : ℂ)*(χ (pKernel w))^2 := by
  classical
  let G := gaussSumK χ ψ
  have he :
      (∑ v ∈ (nonzeroK : Finset K), ∑ u : K,
        χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u))=
        ∑ v ∈ (nonzeroK : Finset K), χ w*G*
          ((χ (pKernel w))^2*(χ (v*(v+w^2)))^2) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv0 := (Finset.mem_filter.mp hv).2
    have hfactor :
        (∑ u : K, χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u))=
        (χ w*χ v)*(∑ u : K, χ u*ψ ((pKernel w+phiKernel w/v)*u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hfactor,gaussSum_scaled χ ψ hχ0 hmul hcube hχnontrivial hzero]
    change χ w*χ v*((χ (pKernel w+phiKernel w/v))^2*G)=_
    calc
      _ = χ w*G*(χ v*(χ (pKernel w+phiKernel w/v))^2) := by ring
      _ = _ := by rw [diagonal_v_weight χ hχ0 hmul hcube w v hv0]
  rw [he,← Finset.mul_sum,← Finset.mul_sum]
  have hsum : (∑ v ∈ (nonzeroK : Finset K), (χ (v*(v+w^2)))^2)=
      (χ ((w^2)^2))^2*G := by
    unfold nonzeroK
    rw [nonzero_sum_complete,scaled_square_jacobi χ ψ hχ0 hmul hcube hχnontrivial
      hzero hadd hsquare hψnontrivial (w^2) (pow_ne_zero 2 hw)]
    simp [hχ0,G]
  rw [hsum]
  have h4 : χ ((w^2)^2)=χ w := by
    rw [show (w^2)^2=w^4 by ring,cubic_character_fourth χ hχ0 hmul hcube]
  rw [h4]
  have h3 := character_value_cube χ hmul hcube w hw
  have hG : G^2=(Fintype.card K : ℂ) :=
    gaussSum_square_card χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  calc
    _ = (χ w)^3*G^2*(χ (pKernel w))^2 := by ring
    _ = _ := by rw [h3,hG,one_mul]

theorem p_character_square (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) (w : K) (hw : w ≠ 1) :
    (χ (pKernel w))^2=(χ (w*(w+1)))^2 := by
  have hd := add_one_ne_zero_charTwo hw
  have he : 1+w ≠ 0 := by simpa only [add_comm] using hd
  unfold pKernel
  rw [cubic_character_div χ hχ0 hmul hcube w ((1+w)^2),pow_two (1+w),
    hmul (1+w) (1+w),hmul w (w+1),add_comm 1 w]
  have h3 := character_value_cube χ hmul hcube (w+1) hd
  have h6 : (χ (w+1))^6=1 := by linear_combination ((χ (w+1))^3+1)*h3
  calc
    _ = (χ w)^2*(χ (w+1))^2*(χ (w+1))^6 := by ring
    _ = _ := by rw [h6,mul_one]; ring

/-- The diagonal r=1 contribution is exactly |K|G. -/
theorem diagonalC_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    diagonalC χ ψ=(Fintype.card K : ℂ)*gaussSumK χ ψ := by
  classical
  unfold diagonalC
  have he :
      (∑ w ∈ (puncturedK : Finset K), ∑ v ∈ (nonzeroK : Finset K), ∑ u : K,
        χ w*χ v*χ u*ψ ((pKernel w+phiKernel w/v)*u))=
        ∑ w ∈ (puncturedK : Finset K), (Fintype.card K : ℂ)*(χ (w*(w+1)))^2 := by
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
    rw [diagonalC_slice χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial w hw0,
      p_character_square χ hχ0 hmul hcube w hw1]
  rw [he,← Finset.mul_sum]
  have hsum : (∑ w ∈ (puncturedK : Finset K), (χ (w*(w+1)))^2)=
      ∑ w : K, (χ (w*(w+1)))^2 := by
    unfold puncturedK
    rw [sum_remove_zero_one]
    simp [add_self_charTwo,hχ0]
  rw [hsum,scaled_square_jacobi χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial (1 : K) one_ne_zero]
  simp [cubic_character_one χ hcube]

end CorrelationDiagonal
end ApnRigidity
