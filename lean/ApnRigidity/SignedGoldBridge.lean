import ApnRigidity.SignedReduction
import ApnRigidity.VBridge

open scoped BigOperators Classical

namespace ApnRigidity

section SignedGoldBridge
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_sgb : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

def signedGoldC (b v : K) : K := 1/((b+1)*v)

def signedGoldL (b : K) : K := b*(b+1)

def signedVWeight (χ : K → ℂ) (v : K) : ℂ := (χ (v*(v+1)))^2

theorem signed_square_phase (ψ : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (b t v : K) :
    ψ (b^2*(t^2+t+1+v/t)) =
      ψ b*ψ (signedGoldL b*t+b^2*v/t) := by
  have he : b^2*(t^2+t+1+v/t)=
      (b*t)^2+b^2+(b^2*t+b^2*v/t) := by ring
  rw [he,hadd ((b*t)^2+b^2) (b^2*t+b^2*v/t),
    hadd ((b*t)^2) (b^2),hsquare (b*t),hsquare b]
  have he' : signedGoldL b*t+b^2*v/t =
      b*t+(b^2*t+b^2*v/t) := by unfold signedGoldL; ring
  rw [he',hadd (b*t) (b^2*t+b^2*v/t)]
  ring

theorem signed_ratio_square (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b) (b : K) :
    χ (b^2/(1+b^2))=(χ (b/(1+b)))^2 := by
  have he : (1+b)^2=1+b^2 := by rw [square_add_charTwo,one_pow]
  rw [← he,← div_pow,pow_two,hmul]
  ring

theorem signedGold_prefactor (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (b v : K) (hb : b ≠ 0) (hb1 : b ≠ 1) (hv : v ≠ 0) :
    χ (b^2/(1+b^2))*χ (v/(1+v))*χ (signedGoldL b)*
      (χ (signedGoldC b v))^2=signedVWeight χ v := by
  have hb' := add_one_ne_zero_charTwo hb1
  have hχ1 : χ 1=1 := cubic_character_one χ hcube
  have hb3 := character_value_cube χ hmul hcube b hb
  have hb'3 := character_value_cube χ hmul hcube (b+1) hb'
  have hv3 := character_value_cube χ hmul hcube v hv
  have hC3 := character_value_cube χ hmul hcube ((b+1)*v) (mul_ne_zero hb' hv)
  unfold signedGoldL signedGoldC signedVWeight
  rw [signed_ratio_square χ hmul,
    cubic_character_div χ hχ0 hmul hcube b (1+b),
    cubic_character_div χ hχ0 hmul hcube v (1+v),
    cubic_character_div χ hχ0 hmul hcube 1 ((b+1)*v),
    hχ1,one_mul,hmul b (b+1),hmul v (v+1)]
  have he : ((χ ((b+1)*v))^2)^2=χ ((b+1)*v) := by
    linear_combination χ ((b+1)*v)*hC3
  rw [he,hmul (b+1) v,add_comm 1 b,add_comm 1 v]
  have hb'6 : (χ (b+1))^6=1 := by
    linear_combination ((χ (b+1))^3+1)*hb'3
  calc
    _ = (χ b)^3*(χ (b+1))^6*((χ v)^2*(χ (v+1))^2) := by ring
    _ = _ := by rw [hb3,hb'6]; ring

/-- The nonzero b,v Gold reduction. The t-sum includes t=0 only
with zero weight, so scaling can be performed on the whole field. -/
theorem signedGold_inner (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω b v : K) (hω : ω^2+ω+1=0) (hb : b ≠ 0) (hb1 : b ≠ 1)
    (hv : v ≠ 0) :
    (∑ t : K, (χ t)^2*χ (v/(1+v))*χ (b^2/(1+b^2))*
        ψ (b^2*(t^2+t+1+v/t)))=
      signedVWeight χ v*ψ b*goldW ψ (signedGoldC b v) b := by
  classical
  let L := signedGoldL b
  let c := signedGoldC b v
  have hb' := add_one_ne_zero_charTwo hb1
  have hL : L ≠ 0 := mul_ne_zero hb hb'
  have hc : c ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero hb' hv)
  have he : (∑ t : K, (χ t)^2*χ (v/(1+v))*χ (b^2/(1+b^2))*
      ψ (b^2*(t^2+t+1+v/t)))=
      (χ (b^2/(1+b^2))*χ (v/(1+v))*ψ b)*
        (∑ t : K, (χ t)^2*ψ (L*t+b^2*v/t)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [signed_square_phase ψ hadd hsquare b t v]
    ring
  -- Multiplication by L is a field permutation.
  have hscale : (∑ t : K, (χ t)^2*ψ (L*t+b^2*v/t))=
      χ L*twistedKl χ ψ (b^3/c) := by
    have hh : (∑ t : K, (χ t)^2*ψ (L*t+b^2*v/t))=
        ∑ z : K, (χ (z/L))^2*ψ (L*(z/L)+b^2*v/(z/L)) := by
      have hs := Equiv.sum_comp (scaleEquivGC L hL)
        (fun z : K => (χ (z/L))^2*ψ (L*(z/L)+b^2*v/(z/L)))
      change (∑ t : K, (χ (L*t/L))^2*ψ (L*(L*t/L)+b^2*v/(L*t/L)))=_ at hs
      have ht : ∀ t : K, L*t/L=t := by
        intro t
        field_simp [hL] <;> ring
      simpa only [ht] using hs
    rw [hh]
    unfold twistedKl
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z=0
    · simp [hz,hχ0]
    · have hphase : L*(z/L)+b^2*v/(z/L)=z+(b^3/c)/z := by
        dsimp [L,c,signedGoldL,signedGoldC]
        field_simp [hb,hb',hv,hz] <;> ring
      rw [hphase,cubic_character_div χ hχ0 hmul hcube]
      have h3 := character_value_cube χ hmul hcube L hL
      have h4 : (χ L)^4=χ L := by linear_combination χ L*h3
      calc
        _ = (χ L)^4*((χ z)^2*ψ (z+b^3/c/z)) := by ring
        _ = _ := by rw [h4]
  have hgold := gold_twisted_kloosterman χ ψ hχ0 hmul hcube
    hχnontrivial hadd hψnontrivial ω c b hω hc hb
  have hK : twistedKl χ ψ (b^3/c)=(χ c)^2*goldW ψ c b := by
    have h3 := character_value_cube χ hmul hcube c hc
    linear_combination -(χ c)^2*hgold-twistedKl χ ψ (b^3/c)*h3
  rw [he,hscale,hK]
  have hpref := signedGold_prefactor χ hχ0 hmul hcube b v hb hb1 hv
  change χ (b^2/(1+b^2))*χ (v/(1+v))*χ L*(χ c)^2 =
    signedVWeight χ v at hpref
  calc
    _ = (χ (b^2/(1+b^2))*χ (v/(1+v))*χ L*(χ c)^2)*
      ψ b*goldW ψ c b := by ring
    _ = _ := by rw [hpref]

noncomputable def signedGoldSum (χ ψ : K → ℂ) : ℂ :=
  ∑ v : K, ∑ b ∈ Finset.univ.filter (fun b : K => b ≠ 0 ∧ b ≠ 1),
    signedVWeight χ v*ψ b*goldW ψ (signedGoldC b v) b

/-- The actual phase sum equals the Gold expression, after square
reindexing and dropping exactly the zero-weight terms b=0,1. -/
theorem signedPhase_gold_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    signedPhaseSum χ ψ=signedGoldSum χ ψ := by
  classical
  let e : K ≃ K := Equiv.ofBijective (fun x => x^2)
      ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  have hsq : ∀ t v : K,
      (∑ k : K, χ (k/(1+k))*ψ (k*(t^2+t+1+v/t)))=
        ∑ b : K, χ (b^2/(1+b^2))*ψ (b^2*(t^2+t+1+v/t)) := by
    intro t v
    exact (Equiv.sum_comp e (fun k : K =>
      χ (k/(1+k))*ψ (k*(t^2+t+1+v/t)))).symm
  unfold signedPhaseSum
  simp_rw [hsq,Finset.mul_sum]
  have he :
      (∑ t ∈ Finset.univ.filter (fun t : K => t ≠ 0), ∑ v : K, ∑ b : K,
        (χ t)^2*χ (v/(1+v))*(χ (b^2/(1+b^2))*ψ (b^2*(t^2+t+1+v/t))))=
      ∑ t : K, ∑ v : K, ∑ b : K,
        (χ t)^2*χ (v/(1+v))*(χ (b^2/(1+b^2))*ψ (b^2*(t^2+t+1+v/t))) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    have ht0 : t=0 := by simpa using ht
    simp [ht0,hχ0]
  rw [he,Finset.sum_comm]
  unfold signedGoldSum
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b ≠ 0 ∧ b ≠ 1
  · rw [if_pos hb]
    by_cases hv : v=0
    · simp [hv,signedVWeight,hχ0]
    · have hh := signedGold_inner χ ψ hχ0 hmul hcube hχnontrivial
        hadd hsquare hψnontrivial ω b v hω hb.1 hb.2 hv
      calc
        _ = ∑ t : K, (χ t)^2*χ (v/(1+v))*χ (b^2/(1+b^2))*
          ψ (b^2*(t^2+t+1+v/t)) := by
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = _ := hh
  · rw [if_neg hb]
    by_cases hb0 : b=0
    · simp [hb0,hχ0]
    · have hb1 : b=1 := by
        by_contra hn
        exact hb ⟨hb0,hn⟩
      simp [hb1,add_self_charTwo,hχ0]

end SignedGoldBridge
end ApnRigidity
