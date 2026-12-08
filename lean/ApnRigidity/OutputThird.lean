import ApnRigidity.OutputTriple

open scoped BigOperators Classical

namespace ApnRigidity

section OutputThird
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- Every weighted triple count is determined by the two actual
values at input sum zero and one. -/
theorem outputTriple_weight_sum (s : ℕ) (f : L → ℂ) :
    (∑ t : L, f t*outputTripleCount s t)=
      (∑ t : L, f t)*outputTripleCount s (1 : L)+
        f 0*(outputTripleCount s (0 : L)-outputTripleCount s (1 : L)) := by
  classical
  have he : ∀ t : L, f t*outputTripleCount s t=
      f t*outputTripleCount s (1 : L)+
        (if t=0 then f 0*(outputTripleCount s (0 : L)-outputTripleCount s (1 : L)) else 0) := by
    intro t
    by_cases ht : t=0
    · subst t
      simp only [if_pos rfl,if_true]
      ring
    · rw [if_neg ht,add_zero,outputTripleCount_nonzero s t ht]
  simp_rw [he,Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  simp

/-- The zero-linear-mask third moment uses only the actual
Dobbertin power-map fibres and the cubic Gauss sum. -/
theorem outputZeroLinear_third (χ ψ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (∑ a : L, (∑ x : L, ψ (a*dobbertin (4^j) x))^3)=
      (Fintype.card L : ℂ)^3+
        2*((Fintype.card L : ℂ)-1)*(Fintype.card L : ℂ)*gaussSumK χ ψ := by
  classical
  let Q : ℂ := Fintype.card L
  let G := gaussSumK χ ψ
  have hG : G^2=Q := gaussSum_square_card χ ψ hχ0 hmul hcube hnontrivial
    hzero hadd hsquare hψnontrivial
  have he : ∀ a : L, (∑ x : L, ψ (a*dobbertin (4^j) x))^3=
      G^3*(2+3*(χ a+(χ a)^2))+
        (if a=0 then Q^3-2*G^3 else 0) := by
    intro a
    by_cases ha : a=0
    · subst a
      simp [hzero,hχ0,Q] <;> ring
    · rw [if_neg ha,add_zero,dobbertin_power_sum ψ (4^j)
        (dobbertinCubeFibres_of_card j hj hcard) a,
        gold_zero_linear χ ψ hχ0 hmul hcube hnontrivial hzero hadd hsquare
          hψnontrivial ω a hω ha]
      change (G*(χ a+(χ a)^2))^3=_
      have h3 := character_value_cube χ hmul hcube a ha
      linear_combination G^3*((χ a)^3+3*(χ a)^2+3*χ a+2)*h3
  obtain ⟨c,hc,hn⟩ := hnontrivial
  simp_rw [he,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    multiplicative_sum_zero χ hmul c hc hn,
    cubic_character_square_sum_zero χ hmul hcube c hc hn]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change G^3*(Q*2)+(Q^3-2*G^3)=Q^3+2*(Q-1)*Q*G
  linear_combination 2*(Q-1)*G*hG

/-- The entire untwisted third moment follows by solving for the
common nonzero-input triple count. No separate horizontal-axis
theorem or signed Walsh formula is assumed. -/
theorem outputWalsh_third (χ ψ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (∑ a : L, (outputWalsh ψ (4^j) a)^3)=
      (Fintype.card L : ℂ)*(2*(Fintype.card L : ℂ)-2*gaussSumK χ ψ) := by
  classical
  let Q : ℂ := Fintype.card L
  let G := gaussSumK χ ψ
  let C0 := outputTripleCount (4^j) (0 : L)
  let C1 := outputTripleCount (4^j) (1 : L)
  have hc0 : C0=3*Q-2 := outputTripleCount_zero j hAPN
  have hQ : Q≠0 := by
    dsimp [Q]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card L ≠ 0)
  have hQ1 : Q-1≠0 := by
    intro h
    have h' : Q=1 := sub_eq_zero.mp h
    have h'' : Fintype.card L=1 := by
      dsimp [Q] at h'
      exact_mod_cast h'
    have hlt : 1<Fintype.card L := by
      rw [hcard]
      exact Nat.one_lt_pow (by decide : (5 : ℕ) ≠ 0) (Nat.one_lt_pow hj (by decide))
    omega
  have hz := outputTriple_fourier ψ (4^j) (0 : L) hzero hadd hψnontrivial
  simp only [zero_mul,zero_add,hzero,one_mul] at hz
  have hsum : (∑ t : L, outputTripleCount (4^j) t)=Q*C1+(C0-C1) := by
    have h := outputTriple_weight_sum (4^j) (fun _ : L => (1 : ℂ))
    simpa [Q,C0,C1] using h
  rw [outputZeroLinear_third χ ψ j hj hcard hχ0 hmul hcube hnontrivial
    hzero hadd hsquare hψnontrivial ω hω,hsum] at hz
  change Q^3+2*(Q-1)*Q*G=Q*(Q*C1+(C0-C1)) at hz
  have hc : Q^2+2*(Q-1)*G=Q*C1+(C0-C1) := by
    apply mul_left_cancel₀ hQ
    linear_combination hz
  have hc1 : C1=Q-2+2*G := by
    apply mul_left_cancel₀ hQ1
    linear_combination -hc-hc0
  have h1 := outputTriple_fourier ψ (4^j) (1 : L) hzero hadd hψnontrivial
  simp only [one_mul] at h1
  change (∑ a : L, (outputWalsh ψ (4^j) a)^3)=
    Q*(∑ t : L, ψ t*outputTripleCount (4^j) t) at h1
  rw [outputTriple_weight_sum (4^j) ψ] at h1
  have hψ : (∑ t : L, ψ t)=0 := by
    simpa only [one_mul] using additive_sum_zero_scaled ψ hadd hψnontrivial 1 one_ne_zero
  rw [hψ,hzero,zero_mul,one_mul,zero_add] at h1
  change _=Q*(C0-C1) at h1
  rw [hc0,hc1] at h1
  change _=Q*(2*Q-2*G)
  linear_combination h1

theorem outputWalsh_untwisted_discrepancy (χ ψ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (∑ a : L, walshCubicDiscrepancy (Fintype.card L : ℂ) (outputWalsh ψ (4^j) a))=
      -2*(Fintype.card L : ℂ)*((Fintype.card L : ℂ)+gaussSumK χ ψ) := by
  unfold walshCubicDiscrepancy
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    outputWalsh_third χ ψ j hj hcard hAPN hχ0 hmul hcube hnontrivial hzero hadd
      hsquare hψnontrivial ω hω,
    outputWalsh_first ψ j hzero hadd hψnontrivial]
  ring


/-- The entire original axis problem is equivalent to one exact
twisted output-Walsh third moment. All other terms are derived from
the APN property, actual power-map fibres, and character laws. -/
theorem axisTraceGoal_iff_twisted_third (χ ψ : L → ℂ) (j : ℕ) (hj : j≠0)
    (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hnontrivial : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    axisTraceGoal j χ ↔
      (∑ a : L, χ a*(outputWalsh ψ (4^j) a)^3)=
        (Fintype.card L : ℂ)^2-3*(Fintype.card L : ℂ)*gaussSumK χ ψ := by
  classical
  let Q : ℂ := Fintype.card L
  let G := gaussSumK χ ψ
  let S := axisTrace (4^j) χ
  let M := ∑ a : L, χ a*(outputWalsh ψ (4^j) a)^3
  have ha := axisTrace_output_discrepancy χ ψ j hj hcard hAPN hχ0 hmul hcube
    hnontrivial hzero hadd hsquare hψnontrivial ω hω
  rw [outputWalsh_untwisted_discrepancy χ ψ j hj hcard hAPN hχ0 hmul hcube
    hnontrivial hzero hadd hsquare hψnontrivial ω hω] at ha
  have ht :
      (∑ a : L, χ a*walshCubicDiscrepancy Q (outputWalsh ψ (4^j) a))=
        M+4*Q*G := by
    have he : ∀ a : L, χ a*walshCubicDiscrepancy Q (outputWalsh ψ (4^j) a)=
        χ a*(outputWalsh ψ (4^j) a)^3-
          (4*Q)*(χ a*outputWalsh ψ (4^j) a) := by
      intro a
      unfold walshCubicDiscrepancy
      ring
    simp_rw [he,Finset.sum_sub_distrib]
    rw [← Finset.mul_sum,outputWalsh_twisted_first χ ψ j hj hcard hχ0 hmul hcube
      hnontrivial hzero hadd hψnontrivial]
    change M-4*Q*(-G)=_
    ring
  change 2*Q*G*(S-G)= -2*Q*(Q+G)+
    2*(∑ a : L, χ a*walshCubicDiscrepancy Q (outputWalsh ψ (4^j) a)) at ha
  rw [ht] at ha
  have hg := gaussSum_quintic_sign χ ψ j hcard hχ0 hmul hcube hnontrivial
    hzero hadd hsquare hψnontrivial
  have hQ : Q≠0 := by
    dsimp [Q]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card L ≠ 0)
  have hG : G≠0 := by
    intro hz
    have h := gaussSum_square_card χ ψ hχ0 hmul hcube hnontrivial hzero hadd
      hsquare hψnontrivial
    change G^2=Q at h
    rw [hz,zero_pow (by decide : (2 : ℕ)≠0)] at h
    exact hQ h.symm
  unfold axisTraceGoal
  rw [← hg]
  change S=G ↔ M=Q^2-3*Q*G
  constructor
  · intro h
    rw [h] at ha
    linear_combination -ha/2
  · intro h
    rw [h] at ha
    apply mul_left_cancel₀ (mul_ne_zero hQ hG)
    linear_combination ha/2

end OutputThird
end ApnRigidity
