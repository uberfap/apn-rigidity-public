import ApnRigidity.CorrelationDiagonal

open scoped BigOperators Classical

namespace ApnRigidity

section CorrelationOffDiagonal
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_co : (2 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 2

def offPhase (w r v : K) : K :=
  (r+1)*(pKernel w+phiKernel w/v)

def offDen (w r b : K) : K :=
  b^2+b+(r+1)*pKernel w

def offV (w r b : K) : K :=
  (r+1)*phiKernel w/offDen w r b

theorem pKernel_ne_zero (w : K) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    pKernel w ≠ 0 := by
  exact div_ne_zero hw0 (pow_ne_zero 2
    (by simpa only [add_comm] using add_one_ne_zero_charTwo hw1))

theorem phiKernel_ne_zero (w : K) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    phiKernel w ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 3 hw0) (pow_ne_zero 2
    (by simpa only [add_comm] using add_one_ne_zero_charTwo hw1))

/-- The nonzero-v frequency constraint is a unique rational fibre,
and is empty precisely at the zero denominator. -/
theorem offPhase_fibre (w r b v : K)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hr1 : r ≠ 1) (hv : v ≠ 0) :
    b^2+b=offPhase w r v ↔ offDen w r b ≠ 0 ∧ v=offV w r b := by
  have hn : (r+1)*phiKernel w ≠ 0 :=
    mul_ne_zero (add_one_ne_zero_charTwo hr1) (phiKernel_ne_zero w hw0 hw1)
  have he : b^2+b=offPhase w r v ↔ offDen w r b*v=(r+1)*phiKernel w := by
    unfold offPhase offDen
    constructor
    · intro h
      rw [h]
      field_simp [hv]
      linear_combination ((r+1)*pKernel w*v)*two_zero_co (K:=K)
    · intro h
      field_simp [hv]
      linear_combination h-((r+1)*pKernel w*v)*two_zero_co (K:=K)
  rw [he]
  constructor
  · intro h
    have hd : offDen w r b ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at h
      exact hn h.symm
    refine ⟨hd,?_⟩
    unfold offV
    apply (eq_div_iff hd).mpr
    simpa only [mul_comm v (offDen w r b)] using h
  · rintro ⟨hd,hv'⟩
    rw [hv']
    unfold offV
    field_simp [hd]

theorem offPhase_reindex (f : K → K → ℂ) (w r : K)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hr1 : r ≠ 1) :
    (∑ v ∈ (nonzeroK : Finset K), ∑ b ∈ quadraticRoots 1 (offPhase w r v), f v b)=
      ∑ b : K, if offDen w r b=0 then 0 else f (offV w r b) b := by
  classical
  unfold quadraticRoots
  simp_rw [Finset.sum_filter,one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hd : offDen w r b=0
  · rw [if_pos hd]
    apply Finset.sum_eq_zero
    intro v hv
    have hv0 := (Finset.mem_filter.mp hv).2
    have hn : ¬ b^2+b=offPhase w r v := fun h =>
      ((offPhase_fibre w r b v hw0 hw1 hr1 hv0).mp h).1 hd
    rw [if_neg hn]
  · rw [if_neg hd]
    have hv0 : offV w r b ≠ 0 := div_ne_zero
      (mul_ne_zero (add_one_ne_zero_charTwo hr1) (phiKernel_ne_zero w hw0 hw1)) hd
    have he :
        (∑ v ∈ (nonzeroK : Finset K), if b^2+b=offPhase w r v then f v b else 0)=
        ∑ v ∈ (nonzeroK : Finset K), if v=offV w r b then f v b else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hf := offPhase_fibre w r b v hw0 hw1 hr1 (Finset.mem_filter.mp hv).2
      have hiff : b^2+b=offPhase w r v ↔ v=offV w r b := by
        constructor
        · exact fun h => (hf.mp h).2
        · exact fun h => hf.mpr ⟨hd,h⟩
      by_cases h : v=offV w r b
      · rw [if_pos (hiff.mpr h),if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')),if_neg h]
    rw [he]
    simp [nonzeroK,hv0]

/-- At fixed w,r,v, scaling u=(r+1)y leaves precisely the
Artin–Schreier character Fourier transform. -/
theorem off_u_fourier (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (w r v : K) (hr1 : r ≠ 1) :
    (∑ u : K, χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
      ψ ((pKernel w+phiKernel w/v)*u))=
      gaussSumK χ ψ*(∑ b ∈ quadraticRoots 1 (offPhase w r v),
        χ w*χ r*χ (r+1)*χ ((1+v)*r+1)*(χ b)^2) := by
  classical
  let R := r+1
  have hR : R ≠ 0 := add_one_ne_zero_charTwo hr1
  let A := χ w*χ r*χ R*χ ((1+v)*r+1)
  have he :
      (∑ u : K, χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
        ψ ((pKernel w+phiKernel w/v)*u))=
      A*(∑ y : K, (χ (y*(y+1)))^2*ψ (offPhase w r v*y)) := by
    calc
      _ = ∑ y : K, χ w*(χ (R*y))^2*χ r*χ ((1+v)*r+1)*(χ (r+R*y+1))^2*
          ψ ((pKernel w+phiKernel w/v)*(R*y)) :=
        (Equiv.sum_comp (scaleEquivGC R hR) (fun u : K =>
          χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
          ψ ((pKernel w+phiKernel w/v)*u))).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        have hy : r+R*y+1=R*(y+1) := by dsimp [R]; ring
        have hp : (pKernel w+phiKernel w/v)*(R*y)=offPhase w r v*y := by
          unfold offPhase
          dsimp [R]
          ring
        rw [hy,hp,hmul R y,hmul R (y+1),hmul y (y+1)]
        dsimp [A]
        have hfour := character_four_eq χ hχ0 hmul hcube R
        calc
          _ = (χ R)^4*(χ w*χ r*χ ((1+v)*r+1)*((χ y*χ (y+1))^2*
              ψ (offPhase w r v*y))) := by ring
          _ = _ := by rw [hfour]; ring
  rw [he,as_character_fourier χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial (offPhase w r v)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp [A,R]
  ring

def offNumer (w r b : K) : K :=
  b^2+b+pKernel w+r*w

/-- After the unique frequency substitution, the remaining linear
factor has the manuscript's rational expression. -/
theorem offV_factor (w r b : K) (hw1 : w ≠ 1) (hd : offDen w r b ≠ 0) :
    (1+offV w r b)*r+1=(r+1)*(offNumer w r b/offDen w r b) := by
  let D := offDen w r b
  have hD : D ≠ 0 := hd
  change (1+(r+1)*phiKernel w/D)*r+1=(r+1)*(offNumer w r b/D)
  apply (mul_right_cancel₀ hD)
  have he : (1+(r+1)*phiKernel w/D)*r+1=(r+1)+r*((r+1)*phiKernel w/D) := by ring
  rw [he,add_mul,mul_assoc r,div_mul_cancel₀ _ hD,mul_assoc (r+1),div_mul_cancel₀ _ hD]
  dsimp [D,offDen,offNumer]
  rw [phiKernel_add_p w hw1]
  linear_combination (r*(r+1)*pKernel w)*two_zero_co (K:=K)

noncomputable def offReducedC (χ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ r ∈ (puncturedK : Finset K), ∑ b : K,
    χ (w*r/(r+1))*(χ b)^2*χ (offNumer w r b/offDen w r b)

theorem offV_weight (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (w r b : K) (hw1 : w ≠ 1) (hr1 : r ≠ 1) :
    (if offDen w r b=0 then 0 else
        χ w*χ r*χ (r+1)*χ ((1+offV w r b)*r+1)*(χ b)^2)=
      χ (w*r/(r+1))*(χ b)^2*χ (offNumer w r b/offDen w r b) := by
  classical
  by_cases hd : offDen w r b=0
  · simp [hd,hχ0]
  · rw [if_neg hd,offV_factor w r b hw1 hd,hmul (r+1) _,
      cubic_character_div χ hχ0 hmul hcube (w*r) (r+1),hmul w r]
    rw [cubic_character_div χ hχ0 hmul hcube (offNumer w r b) (offDen w r b)]
    ring

/-- Full off-diagonal Fourier reduction, from the actual expanded
correlation to the manuscript's U'. -/
theorem offDiagonalC_reduced (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    offDiagonalC χ ψ=gaussSumK χ ψ*offReducedC χ := by
  classical
  unfold offDiagonalC offReducedC
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
  rw [Finset.sum_comm]
  have hswap :
      (∑ v ∈ (nonzeroK : Finset K), ∑ u : K, ∑ r ∈ (puncturedK : Finset K),
        χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
          ψ ((pKernel w+phiKernel w/v)*u))=
      ∑ r ∈ (puncturedK : Finset K), ∑ v ∈ (nonzeroK : Finset K), ∑ u : K,
        χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
          ψ ((pKernel w+phiKernel w/v)*u) := by
    calc
      _ = ∑ v ∈ (nonzeroK : Finset K), ∑ r ∈ (puncturedK : Finset K), ∑ u : K,
        χ w*(χ u)^2*χ r*χ ((1+v)*r+1)*(χ (r+u+1))^2*
          ψ ((pKernel w+phiKernel w/v)*u) := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 := (Finset.mem_filter.mp hr).2.2
  simp_rw [off_u_fourier χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
    hψnontrivial w r _ hr1]
  rw [← Finset.mul_sum,offPhase_reindex _ w r hw0 hw1 hr1]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  exact offV_weight χ hχ0 hmul hcube w r b hw1 hr1

end CorrelationOffDiagonal
end ApnRigidity
