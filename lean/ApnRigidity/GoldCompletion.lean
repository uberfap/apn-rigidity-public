import ApnRigidity.GaussCompletion
import ApnRigidity.OrdinaryCorrelation

open scoped BigOperators Classical

namespace ApnRigidity

section GoldCompletion
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def ordinaryKl (ψ : K → ℂ) (h : K) : ℂ :=
  ∑ u ∈ Finset.univ.filter (fun u : K => u ≠ 0), ψ (u+h/u)

noncomputable def completedH (ψ : K → ℂ) (v : K) : ℂ :=
  ∑ x : K, ψ x*ordinaryKl ψ (x^3*(x+1)/v)

theorem fourth_surjective_charTwo : Function.Surjective (fun x : K => x^4) := by
  intro a
  obtain ⟨b,hb⟩ := square_surjective_charTwo a
  obtain ⟨x,hx⟩ := square_surjective_charTwo b
  change b^2=a at hb
  change x^2=b at hx
  refine ⟨x,?_⟩
  calc
    x^4=(x^2)^2 := by ring
    _=a := by rw [hx,hb]

theorem fourth_injective_charTwo : Function.Injective (fun x : K => x^4) := by
  intro x y h
  apply eq_of_square_eq_charTwo
  apply eq_of_square_eq_charTwo
  calc
    (x^2)^2=x^4 := by ring
    _=y^4 := h
    _=(y^2)^2 := by ring

theorem additive_fourth (ψ : K → ℂ) (hsquare : ∀ x, ψ (x^2)=ψ x) (x : K) :
    ψ (x^4)=ψ x := by
  rw [show x^4=(x^2)^2 by ring,hsquare,hsquare]

theorem cubic_character_fourth (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) (x : K) :
    χ (x^4)=χ x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [show x^4=x*x^3 by ring,hmul,hcube x hx,mul_one]

/-- Fourth-power reindexing on the exact nonzero domain. -/
theorem fourth_scaled_sum (f : K → ℂ) (v : K) (hv : v ≠ 0) :
    (∑ u ∈ Finset.univ.filter (fun u : K => u ≠ 0), f u)=
      ∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0), f (z^4/v) := by
  classical
  symm
  apply Finset.sum_bij (fun z _ => z^4/v)
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      div_ne_zero (pow_ne_zero 4 (Finset.mem_filter.mp hz).2) hv⟩
  · intro z hz z' hz' he
    apply fourth_injective_charTwo
    exact mul_right_cancel₀ hv ((div_eq_div_iff hv hv).mp he)
  · intro u hu
    obtain ⟨z,hz⟩ := fourth_surjective_charTwo (u*v)
    change z^4=u*v at hz
    have hu0 := (Finset.mem_filter.mp hu).2
    have hz0 : z ≠ 0 := by
      intro h
      exact (mul_ne_zero hu0 hv) (by simpa [h] using hz.symm)
    refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz0⟩,?_⟩
    rw [hz,mul_div_cancel_right₀ _ hv]
  · intros
    rfl

/-- The inner completed phase is exactly the Gold translation from
the initial verified module. -/
theorem completedH_inner (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (v z : K)
    (hv : v ≠ 0) (hz : z ≠ 0) :
    (∑ x : K, ψ x*ψ (z^4/v+(x^3*(x+1)/v)/(z^4/v)))=
      ψ (z^4/v+z)*goldW ψ (1/z) 0 := by
  classical
  have he : (∑ x : K, ψ x*ψ (z^4/v+(x^3*(x+1)/v)/(z^4/v)))=
      ψ (z^4/v)*(∑ y : K, ψ (y^3/z+(z+1)*y)) := by
    calc
      _ = ∑ y : K, ψ (z*y)*ψ (z^4/v+((z*y)^3*(z*y+1)/v)/(z^4/v)) :=
        (Equiv.sum_comp (scaleEquivGC z hz)
          (fun x : K => ψ x*ψ (z^4/v+(x^3*(x+1)/v)/(z^4/v)))).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        have hp : ((z*y)^3*(z*y+1)/v)/(z^4/v)=y^4+y^3/z := by
          field_simp [hv,hz] <;> ring
        rw [hp,hadd (z^4/v) (y^4+y^3/z),hadd (y^4) (y^3/z),
          additive_fourth ψ hsquare y]
        have hf : y^3/z+(z+1)*y=y^3/z+(z*y+y) := by ring
        rw [hf,hadd (y^3/z) (z*y+y),hadd (z*y) y]
        ring
  rw [he,gold_sum_translation ψ hadd (additive_character_as_one ψ hzero hadd hsquare) z hz,
    ← mul_assoc,← hadd]
  unfold goldW
  simp only [zero_mul,add_zero]
  have hh : ∀ y : K, 1/z*y^3=y^3/z := by
    intro y
    ring
  simp_rw [hh]

theorem completedH_reindex (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (v : K) (hv : v ≠ 0) :
    completedH ψ v=
      ∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
        ψ (z^4/v+z)*goldW ψ (1/z) 0 := by
  classical
  unfold completedH ordinaryKl
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,
    fourth_scaled_sum (fun u => ∑ x : K, ψ x*ψ (u+(x^3*(x+1)/v)/u)) v hv]
  apply Finset.sum_congr rfl
  intro z hz
  exact completedH_inner ψ hzero hadd hsquare v z hv (Finset.mem_filter.mp hz).2

/-- Exact evaluation of the final Kloosterman-weighted sum in §84.5.
No sign of the Gauss sum is assumed. The value also covers v=1. -/
theorem completedH_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω v : K) (hω : ω^2+ω+1=0) (hv : v ≠ 0) :
    completedH ψ v=(Fintype.card K : ℂ)*
      (χ (1+1/v)+(χ (1+1/v))^2) := by
  classical
  let G := gaussSumK χ ψ
  obtain ⟨a,ha⟩ := fourth_surjective_charTwo ((1 : K)/v)
  change a^4=1/v at ha
  have he : completedH ψ v=
      ∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
        G*((χ z+(χ z)^2)*ψ ((1+a)*z)) := by
    rw [completedH_reindex ψ hzero hadd hsquare v hv]
    apply Finset.sum_congr rfl
    intro z hz
    have hz0 := (Finset.mem_filter.mp hz).2
    rw [gold_zero_linear χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
      hψnontrivial ω (1/z) hω (div_ne_zero one_ne_zero hz0),
      cubic_character_div χ hχ0 hmul hcube]
    have hχ1 := cubic_character_one χ hcube
    rw [hχ1,one_mul]
    have hp : z^4/v=(a*z)^4 := by rw [mul_pow,ha]; ring
    have hphase : ψ (z^4/v+z)=ψ ((1+a)*z) := by
      rw [hp,hadd,additive_fourth ψ hsquare]
      have hh : (1+a)*z=a*z+z := by ring
      rw [hh,hadd]
    rw [hphase]
    change ψ ((1+a)*z)*(G*((χ z)^2+((χ z)^2)^2))=_
    linear_combination (ψ ((1+a)*z)*G*χ z)*character_value_cube χ hmul hcube z hz0
  rw [he]
  have hall :
      (∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0),
        G*((χ z+(χ z)^2)*ψ ((1+a)*z)))=
      ∑ z : K, G*((χ z+(χ z)^2)*ψ ((1+a)*z)) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ hz
    have hz0 : z=0 := by simpa using hz
    simp [hz0,hχ0]
  rw [hall,← Finset.mul_sum]
  simp_rw [add_mul (χ _) ((χ _)^2)]
  rw [Finset.sum_add_distrib,
    gaussSum_scaled χ ψ hχ0 hmul hcube hχnontrivial hzero (1+a),
    gaussSum_scaled_square χ ψ hχ0 hmul hcube hχnontrivial hzero hsquare (1+a)]
  have hs : G^2=(Fintype.card K : ℂ) :=
    gaussSum_square_card χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare hψnontrivial
  have hpow : (1+a)^4=1+1/v := by
    calc
      _ = ((1+a)^2)^2 := by ring
      _ = 1+a^4 := by rw [square_add_charTwo,one_pow,square_add_charTwo,one_pow]; ring
      _ = _ := by rw [ha]
  have hchar : χ (1+1/v)=χ (1+a) := by
    rw [← hpow,cubic_character_fourth χ hχ0 hmul hcube]
  rw [hchar]
  change G*((χ (1+a))^2*G+χ (1+a)*G)=_
  linear_combination ((χ (1+a))^2+χ (1+a))*hs

/-- The final v-weighted completion of H in §84.5. -/
noncomputable def completedV (χ ψ : K → ℂ) : ℂ :=
  ∑ v : K, (χ (v*(v+1)))^2*completedH ψ v

/-- The two surviving character products are ordinary translated
characters on the punctured field. -/
theorem completedV_weights (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (v : K) (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    (χ (v*(v+1)))^2*(χ (1+1/v)+(χ (1+1/v))^2)=
      χ v+χ (v+1) := by
  have he : 1+1/v=(v+1)/v := by field_simp [hv0] <;> ring
  rw [he,cubic_character_div χ hχ0 hmul hcube,hmul v (v+1)]
  have h₀ := character_value_cube χ hmul hcube v hv0
  have h₁ := character_value_cube χ hmul hcube (v+1) (add_one_ne_zero_charTwo hv1)
  have hp : (χ v)^4=χ v := by linear_combination χ v*h₀
  have hp' : (χ v)^6=1 := by linear_combination ((χ v)^3+1)*h₀
  have hq : (χ (v+1))^4=χ (v+1) := by linear_combination χ (v+1)*h₁
  calc
    _ = (χ v)^4*(χ (v+1))^3+(χ v)^6*(χ (v+1))^4 := by ring
    _ = _ := by rw [hp,h₁,hp',hq,mul_one,one_mul]

/-- The terminal weighted Gold completion is exactly -2|K|. -/
theorem completedV_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    completedV χ ψ= -2*(Fintype.card K : ℂ) := by
  classical
  unfold completedV
  have he : (∑ v : K, (χ (v*(v+1)))^2*completedH ψ v)=
      ∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ v ≠ 1),
        (Fintype.card K : ℂ)*(χ v+χ (v+1)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v ≠ 0 ∧ v ≠ 1
    · rw [if_pos h,completedH_value χ ψ hχ0 hmul hcube hχnontrivial
        hzero hadd hsquare hψnontrivial ω v hω h.1]
      calc
        _ = (Fintype.card K : ℂ)*
            ((χ (v*(v+1)))^2*(χ (1+1/v)+(χ (1+1/v))^2)) := by ring
        _ = _ := by rw [completedV_weights χ hχ0 hmul hcube v h.1 h.2]
    · rw [if_neg h]
      by_cases hv : v=0
      · simp [hv,hχ0]
      · have hv1 : v=1 := by
          by_contra hn
          exact h ⟨hv,hn⟩
        simp [hv1,add_self_charTwo,hχ0]
  rw [he,← Finset.mul_sum,Finset.sum_add_distrib,
    sum_remove_zero_one χ,sum_remove_zero_one (fun v => χ (v+1))]
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have ho := multiplicative_sum_zero χ hmul c hc hn
  have htranslate : (∑ v : K, χ (v+1))=0 :=
    (Equiv.sum_comp (translationEquivOC 1) χ).trans ho
  -- The translation is a field permutation; the two punctures cost one each.
  rw [ho,htranslate]
  simp [hχ0,cubic_character_one χ hcube,add_self_charTwo]
  <;> ring

end GoldCompletion
end ApnRigidity
