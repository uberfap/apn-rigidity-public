import ApnRigidity.MobiusCompletion
import ApnRigidity.CorrelationDiagonal

open scoped BigOperators Classical

namespace ApnRigidity

section FourthJacobi
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- A squarefree split cubic projective Jacobi sum, written as an
affine sum plus its point at infinity. The first two roots are
distinct; the third may coincide with either. -/
theorem splitCubicJacobi (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (t u : K) (ht : t≠1) :
    (∑ k : K, χ ((k+1)*(k+t)*((u+1)*k+u)))=
      gaussSumK χ ψ*(χ ((t+1)*((u+1)*t+u)))^2-χ (u+1) := by
  classical
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  let a := (u+1)*t+u
  let f : K → ℂ := fun y => χ ((t+1)^2*y*(1+a*y))
  have ht' : 1+t≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo ht
  have ht'' : t+1≠0 := add_one_ne_zero_charTwo ht
  have he :
      (∑ k ∈ Finset.univ.filter (fun k : K => k≠t),
        χ ((k+1)*(k+t)*((u+1)*k+u)))=
      ∑ y ∈ Finset.univ.filter (fun y : K => y≠1), f y := by
    apply Finset.sum_bij (fun k _ => (k+1)/(k+t))
    · intro k hk
      have hkt := (Finset.mem_filter.mp hk).2
      have hd : k+t≠0 := add_ne_zero_of_ne_charTwo hkt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro h
      have hh := (div_eq_iff hd).mp h
      have h' : (1 : K)=t := by linear_combination hh
      exact ht h'.symm
    · intro k hk l hl h
      have hd : k+t≠0 := add_ne_zero_of_ne_charTwo (Finset.mem_filter.mp hk).2
      have hd' : l+t≠0 := add_ne_zero_of_ne_charTwo (Finset.mem_filter.mp hl).2
      have hh := (div_eq_div_iff hd hd').mp h
      apply mul_right_cancel₀ ht''
      linear_combination hh+(k-l)*htwo
    · intro y hy
      have hy1 := (Finset.mem_filter.mp hy).2
      have hd : 1+y≠0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hy1
      let k := (1+t*y)/(1+y)
      have hkt : k+t=(1+t)/(1+y) := by
        dsimp [k]
        field_simp [hd]
        linear_combination (t*y)*htwo
      have hk : k+t≠0 := by rw [hkt]; exact div_ne_zero ht' hd
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · intro hh
        rw [hh,add_self_charTwo] at hk
        exact hk rfl
      · rw [hkt]
        dsimp [k]
        field_simp [hd,ht']
        ring_nf <;> simp [htwo]
    · intro k hk
      have hd : k+t≠0 := add_ne_zero_of_ne_charTwo (Finset.mem_filter.mp hk).2
      let y := (k+1)/(k+t)
      have hy : 1+y=(1+t)/(k+t) := by
        dsimp [y]
        field_simp [hd]
        linear_combination k*htwo
      have hy0 : 1+y≠0 := by rw [hy]; exact div_ne_zero ht' hd
      have hy' : y*(k+t)=k+1 := by
        dsimp [y]
        exact div_mul_cancel₀ _ hd
      have hc : (1+y)*(k+t)=t+1 := by
        rw [hy,div_mul_cancel₀ _ hd,add_comm 1 t]
      have hd3 : ((u+1)*k+u)*(1+y)=1+a*y := by
        apply mul_right_cancel₀ hd
        rw [mul_assoc,hc,add_mul (1 : K) (a*y) (k+t),one_mul,mul_assoc a y,hy']
        dsimp [a]
        linear_combination -t*htwo
      have hpoly :
          (k+1)*(k+t)*((u+1)*k+u)*(1+y)^3=(t+1)^2*y*(1+a*y) := by
        calc
          _=y*((1+y)*(k+t))^2*(((u+1)*k+u)*(1+y)) := by rw [← hy']; ring
          _=_ := by rw [hc,hd3]; ring
      change χ ((k+1)*(k+t)*((u+1)*k+u))=f y
      unfold f
      rw [← hpoly,hmul ((k+1)*(k+t)*((u+1)*k+u)) ((1+y)^3),hcube (1+y) hy0,mul_one]
  have hleft :
      (∑ k ∈ Finset.univ.filter (fun k : K => k≠t),
        χ ((k+1)*(k+t)*((u+1)*k+u)))=
      ∑ k : K, χ ((k+1)*(k+t)*((u+1)*k+u)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k=t
    · subst k
      simp [add_self_charTwo,hχ0]
    · simp [h]
  rw [hleft] at he
  rw [he]
  have hright : (∑ y ∈ Finset.univ.filter (fun y : K => y≠1), f y)=
      (∑ y : K, f y)-f 1 := by
    have hs : Finset.univ.filter (fun y : K => y≠1)=(Finset.univ : Finset K).erase 1 := by
      ext y
      simp
    rw [hs]
    have h := Finset.sum_erase_add (Finset.univ : Finset K) f (Finset.mem_univ 1)
    linear_combination h
  rw [hright]
  have hboundary : f 1=χ (u+1) := by
    unfold f
    have h : 1+a=(t+1)*(u+1) := by dsimp [a]; ring
    simp only [mul_one]
    rw [h,show (t+1)^2*((t+1)*(u+1))=(t+1)^3*(u+1) by ring,
      hmul,hcube _ ht'',one_mul]
  rw [hboundary]
  congr 1
  have hsum : (∑ y : K, χ (y*(1+a*y)))=(χ a)^2*gaussSumK χ ψ := by
    by_cases ha : a=0
    · obtain ⟨c,hc,hnc⟩ := hn
      simp [ha,hχ0,multiplicative_sum_zero χ hmul c hc hnc]
    · have hia : 1/a≠0 := div_ne_zero one_ne_zero ha
      have hs := Equiv.sum_comp (scaleEquivGC (1/a) hia)
        (fun y : K => χ (y*(1+a*y)))
      change (∑ y : K, χ (((1/a)*y)*(1+a*((1/a)*y))))=_ at hs
      rw [← hs]
      have hterm : ∀ y : K, χ (((1/a)*y)*(1+a*((1/a)*y)))=
          (χ a)^2*χ (y^2+y) := by
        intro y
        have h : ((1/a)*y)*(1+a*((1/a)*y))=(1/a)*(y^2+y) := by
          field_simp [ha] <;> ring
        rw [h,hmul,cubic_character_div χ hχ0 hmul hcube,
          cubic_character_one χ hcube,one_mul]
      simp_rw [hterm]
      rw [← Finset.mul_sum,artinSchreier_character_gauss χ ψ hmul hn
        hzero hadd hsquare hψn]
  unfold f
  simp_rw [show ∀ y : K, (t+1)^2*y*(1+a*y)=(t+1)^2*(y*(1+a*y)) by
    intro y; ring,hmul ((t+1)^2)]
  rw [← Finset.mul_sum,hsum,hmul (t+1) a]
  rw [show (t+1)^2=(t+1)*(t+1) by ring,hmul]
  ring

end FourthJacobi
end ApnRigidity
