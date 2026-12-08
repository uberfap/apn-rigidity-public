import ApnRigidity.GoldKloosterman
import ApnRigidity.PolynomialBoundary

open scoped BigOperators Classical

namespace ApnRigidity

section OrdinaryCorrelation
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_oc : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

def translationEquivOC (a : K) : K ≃ K :=
  { toFun := fun x => x+a
    invFun := fun x => x-a
    left_inv := fun x => add_sub_cancel_right x a
    right_inv := fun x => sub_add_cancel x a }

/-- The ordinary ratio-character sum, including its diagonal fibre. -/
theorem ordinary_ratio_sum (χ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (a : K) :
    (∑ B : K, χ B*(χ (B+a))^2)=
      (if a=0 then (Fintype.card K : ℂ) else 0)-1 := by
  classical
  have hχ1 := cubic_character_one χ hcube
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have ho := multiplicative_sum_zero χ hmul c hc hn
  by_cases ha : a=0
  · subst a
    rw [if_pos rfl]
    have he : (∑ B : K, χ B*(χ (B+0))^2)=
        ∑ B : K, ((1 : ℂ)-(if B=0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : B=0
      · simp [hB,hχ0]
      · rw [if_neg hB,add_zero]
        calc
          _ = (χ B)^3 := by ring
          _ = 1 := character_value_cube χ hmul hcube B hB
          _ = _ := by ring
    rw [he,Finset.sum_sub_distrib]
    simp
  · rw [if_neg ha]
    have he : (∑ B : K, χ B*(χ (B+a))^2)=
        ∑ t : K, χ (t+a)*(χ t)^2 := by
      calc
        _ = ∑ t : K, χ (t+a)*(χ ((t+a)+a))^2 :=
          (Equiv.sum_comp (translationEquivOC a)
            (fun B : K => χ B*(χ (B+a))^2)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          rw [add_assoc,add_self_charTwo,add_zero]
    rw [he]
    have hf : (∑ t : K, χ (t+a)*(χ t)^2)=
        ∑ t : K, (χ (1+a/t)-(if t=0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t=0
      · simp [ht,hχ0,hχ1]
      · rw [if_neg ht,sub_zero]
        have hp : (1+a/t)*t=t+a := by field_simp [ht] <;> ring
        have hprod : χ (1+a/t)*χ t=χ (t+a) := by rw [← hmul,hp]
        have h3 := character_value_cube χ hmul hcube t ht
        calc
          _ = (χ (1+a/t)*χ t)*(χ t)^2 := by rw [hprod]
          _ = χ (1+a/t)*(χ t)^3 := by ring
          _ = _ := by rw [h3,mul_one]
    rw [hf,Finset.sum_sub_distrib]
    have hs : (∑ t : K, χ (1+a/t))=0 := by
      calc
        _ = ∑ t : K, χ (1+t) :=
          Equiv.sum_comp (reciprocalEquiv a ha) (fun t : K => χ (1+t))
        _ = ∑ t : K, χ (t+1) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [add_comm 1 t]
        _ = ∑ t : K, χ t := Equiv.sum_comp (translationEquivOC 1) χ
        _ = 0 := ho
    rw [hs]
    simp

theorem scaled_ordinary_ratio_sum (χ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (α β : K) (hβ : β ≠ 0) :
    (∑ B : K, χ B*(χ (α+β*B))^2)=
      (χ β)^2*((if α=0 then (Fintype.card K : ℂ) else 0)-1) := by
  have he : (∑ B : K, χ B*(χ (α+β*B))^2)=
      ∑ B : K, (χ β)^2*(χ B*(χ (B+α/β))^2) := by
    apply Finset.sum_congr rfl
    intro B _
    have h : α+β*B=β*(B+α/β) := by field_simp [hβ] <;> ring
    rw [h,hmul]
    ring
  rw [he,← Finset.mul_sum,ordinary_ratio_sum χ hχ0 hmul hcube hχnontrivial]
  by_cases ha : α=0
  · simp [ha]
  · have hq : α/β ≠ 0 := div_ne_zero ha hβ
    simp [ha,hq]

/-- The actual unrestricted ordinary correlation U0 of §84(9). -/
noncomputable def ordinaryU (χ : K → ℂ) : ℂ :=
  ∑ x : K, ∑ y : K, ∑ B : K,
    χ B*χ (y*(y+1))*(χ (1+y*x^3+y*B*(x+1)))^2

theorem ordinaryU_inner (χ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (x y : K) :
    (∑ B : K, χ B*χ (y*(y+1))*(χ (1+y*x^3+y*B*(x+1)))^2)=
      if y=0 then 0 else
        (χ (x+1))^2*χ (y+1)*
          ((if 1+y*x^3=0 then (Fintype.card K : ℂ) else 0)-1) := by
  classical
  by_cases hy : y=0
  · simp [hy,hχ0]
  · rw [if_neg hy]
    by_cases hx : x=1
    · obtain ⟨c,hc,hn⟩ := hχnontrivial
      have ho := multiplicative_sum_zero χ hmul c hc hn
      subst x
      simp only [add_self_charTwo,mul_zero,add_zero,hχ0,zero_pow (by decide : 2 ≠ 0),zero_mul]
      rw [← Finset.sum_mul,← Finset.sum_mul,ho,zero_mul,zero_mul]
    · have hβ : y*(x+1) ≠ 0 := mul_ne_zero hy (add_one_ne_zero_charTwo hx)
      have he :
          (∑ B : K, χ B*χ (y*(y+1))*(χ (1+y*x^3+y*B*(x+1)))^2)=
          ∑ B : K, χ (y*(y+1))*(χ B*(χ ((1+y*x^3)+(y*(x+1))*B))^2) := by
        apply Finset.sum_congr rfl
        intro B _
        have hh : 1+y*x^3+y*B*(x+1)=(1+y*x^3)+(y*(x+1))*B := by ring
        rw [hh]
        ring
      rw [he,← Finset.mul_sum,scaled_ordinary_ratio_sum χ hχ0 hmul hcube
        hχnontrivial (1+y*x^3) (y*(x+1)) hβ,
        hmul y (y+1),hmul y (x+1)]
      have h3 := character_value_cube χ hmul hcube y hy
      calc
        _ = (χ y)^3*((χ (x+1))^2*χ (y+1)*
              ((if 1+y*x^3=0 then (Fintype.card K : ℂ) else 0)-1)) := by ring
        _ = _ := by rw [h3,one_mul]

/-- A single y solves the alpha=0 equation when x is nonzero. -/
theorem ordinary_zero_parameter (x y : K) (hx : x ≠ 0) :
    1+y*x^3=0 ↔ y=1/x^3 := by
  have h3 := pow_ne_zero 3 hx
  constructor
  · intro h
    apply (eq_div_iff h3).mpr
    linear_combination h-two_zero_oc (K:=K)
  · intro h
    have hh := (eq_div_iff h3).mp h
    linear_combination hh+two_zero_oc (K:=K)

theorem ordinaryU_weight (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (χ (x+1))^2*χ (1/x^3+1)=χ (quadraticA x) := by
  have hx1' := add_one_ne_zero_charTwo hx1
  have he : (x+1)^2*(1/x^3+1)=quadraticA x*((x+1)/x)^3 := by
    have hf : x^3+1=(x+1)*quadraticA x := by
      unfold quadraticA
      linear_combination -(x^2+x)*two_zero_oc (K:=K)
    have hdiv : 1/x^3+1=(x^3+1)/x^3 := by field_simp [hx0] <;> ring
    rw [hdiv,hf,div_pow]
    ring
  have h := congrArg χ he
  rw [hmul ((x+1)^2) (1/x^3+1),hmul (quadraticA x) (((x+1)/x)^3),
    hcube _ (div_ne_zero hx1' hx0),mul_one,pow_two (x+1),hmul (x+1) (x+1)] at h
  calc
    _ = χ (x+1)*χ (x+1)*χ (1/x^3+1) := by ring
    _ = _ := h

/-- Complete evaluation of the ordinary correlation (10), with the
actual Gauss sum and all zero and diagonal terms retained. -/
theorem ordinaryU_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    ordinaryU χ=(Fintype.card K : ℂ)*(gaussSumK χ ψ-2) := by
  classical
  let s : ℂ := Fintype.card K
  let w : K → ℂ := fun y => if y=0 then 0 else χ (y+1)
  let H : K → ℂ := fun x => ∑ y : K, w y*(if 1+y*x^3=0 then s else 0)
  let C : ℂ := ∑ y : K, w y
  have he : ordinaryU χ=
      ∑ x : K, (χ (x+1))^2*(H x-C) := by
    unfold ordinaryU
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = ∑ y : K, (χ (x+1))^2*
          (w y*((if 1+y*x^3=0 then s else 0)-1)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [ordinaryU_inner χ hχ0 hmul hcube hχnontrivial x y]
        by_cases hy : y=0
        · simp [w,hy]
        · simp only [w,if_neg hy,s]
          ring
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [mul_sub,mul_one]
        rw [Finset.sum_sub_distrib]
  rw [he]
  have hform : (∑ x : K, (χ (x+1))^2*(H x-C))=
      (∑ x : K, (χ (x+1))^2*H x)-
        (∑ x : K, (χ (x+1))^2*C) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hform,← Finset.sum_mul]
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have hortho : (∑ x : K, (χ (x+1))^2)=0 := by
    calc
      _ = ∑ x : K, (χ x)^2 :=
        Equiv.sum_comp (translationEquivOC 1) (fun x : K => (χ x)^2)
      _ = 0 := cubic_character_square_sum_zero χ hmul hcube c hc hn
  rw [hortho,zero_mul,sub_zero]
  have hmain : (∑ x : K, (χ (x+1))^2*H x)=
      ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1),
        s*χ (quadraticA x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx0 : x=0
    · subst x
      simp [H,hχ0]
    · by_cases hx1 : x=1
      · subst x
        simp [add_self_charTwo,hχ0]
      · rw [if_pos ⟨hx0,hx1⟩]
        have hH : H x=s*χ (1/x^3+1) := by
          unfold H
          simp_rw [ordinary_zero_parameter x _ hx0,mul_ite,mul_zero]
          have hy : (1 : K)/x^3 ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 3 hx0)
          simp [w,hy,hx0,mul_comm]
        rw [hH]
        calc
          _ = s*((χ (x+1))^2*χ (1/x^3+1)) := by ring
          _ = _ := by rw [ordinaryU_weight χ hmul hcube x hx0 hx1]
  rw [hmain,← Finset.mul_sum,sum_remove_zero_one,
    quadraticA_character_sum χ ψ hmul ⟨c,hc,hn⟩ hzero hadd hsquare hψnontrivial ω hω]
  have hA0 : quadraticA (0 : K)=1 := by simp [quadraticA]
  have hA1 : quadraticA (1 : K)=1 := by simp [quadraticA,add_self_charTwo]
  rw [hA0,hA1,cubic_character_one χ hcube]
  change s*(gaussSumK χ ψ-1-1)=s*(gaussSumK χ ψ-2)
  ring

end OrdinaryCorrelation
end ApnRigidity
