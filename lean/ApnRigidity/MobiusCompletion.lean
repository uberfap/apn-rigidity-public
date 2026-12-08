import ApnRigidity.CorrelationOffDiagonal

open scoped BigOperators Classical

namespace ApnRigidity

section MobiusCompletion
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_mc : (2 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 2

def mobiusArg (w B x : K) : K :=
  x*((B+pKernel w)+(B+phiKernel w)*x)/((B+pKernel w)+B*x)

theorem punctured_mobius_sum (f : K → ℂ) :
    (∑ r ∈ (puncturedK : Finset K), f (r/(1+r)))=
      ∑ x ∈ (puncturedK : Finset K), f x := by
  classical
  have hmap : ∀ r ∈ (puncturedK : Finset K), r/(1+r) ∈ (puncturedK : Finset K) := by
    intro r hr
    obtain ⟨hr0,hr1⟩ := (Finset.mem_filter.mp hr).2
    have hd : 1+r ≠ 0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hr1
    have h1 : r/(1+r) ≠ 1 := by
      intro h
      have hh := (div_eq_iff hd).mp h
      have hz : (1 : K)=0 := by linear_combination -hh
      exact one_ne_zero hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,div_ne_zero hr0 hd,h1⟩
  have hinv : ∀ r ∈ (puncturedK : Finset K), (r/(1+r))/(1+r/(1+r))=r := by
    intro r hr
    have hr1 := (Finset.mem_filter.mp hr).2.2
    have hs := ratioInvolution_sq r
    have hh := (Finset.mem_filter.mp (hmap r hr)).2.2
    simpa only [ratioInvolution,if_neg hr1,if_neg hh] using hs
  apply Finset.sum_bij (fun r _ => r/(1+r))
  · exact hmap
  · intro r hr t ht h
    have h₁ := hinv r hr
    have h₂ := hinv t ht
    rw [h] at h₁
    exact h₁.symm.trans h₂
  · intro x hx
    exact ⟨x/(1+x),hmap x hx,hinv x hx⟩
  · intros
    rfl

/-- The rational expression in U' becomes the completed Möbius
kernel. The zero denominator is preserved, not cancelled. -/
theorem off_mobius_arg (w r b : K) (hw1 : w ≠ 1) (hr1 : r ≠ 1) :
    (r/(r+1))*(offNumer w r b/offDen w r b)=
      mobiusArg w (b^2+b) (r/(1+r)) := by
  have hR := add_one_ne_zero_charTwo hr1
  have hd : 1+r ≠ 0 := by simpa only [add_comm] using hR
  let B := b^2+b
  let p := pKernel w
  let f := phiKernel w
  have hf : f=w+p := phiKernel_add_p w hw1
  have hden : B+p+B*(r/(1+r))=offDen w r b/(1+r) := by
    unfold offDen
    change B+p+B*(r/(1+r))=(B+(r+1)*p)/(1+r)
    field_simp [hd]
    linear_combination B*r*two_zero_mc (K:=K)
  have hnum : B+p+(B+f)*(r/(1+r))=offNumer w r b/(1+r) := by
    unfold offNumer
    change B+p+(B+f)*(r/(1+r))=(B+p+r*w)/(1+r)
    rw [hf]
    field_simp [hd]
    linear_combination (r*(B+p))*two_zero_mc (K:=K)
  unfold mobiusArg
  change _ = (r/(1+r))*(B+p+(B+f)*(r/(1+r)))/(B+p+B*(r/(1+r)))
  rw [hnum,hden,add_comm r 1]
  by_cases hz : offDen w r b=0
  · simp [hz]
  · field_simp [hd,hz] <;> ring

noncomputable def mobiusComplete (χ : K → ℂ) (w B : K) : ℂ :=
  ∑ x : K, χ (mobiusArg w B x)

noncomputable def mobiusTotal (χ : K → ℂ) : ℂ :=
  ∑ w ∈ (puncturedK : Finset K), ∑ b : K,
    χ w*(χ b)^2*mobiusComplete χ w (b^2+b)

theorem mobiusArg_zero (w B : K) : mobiusArg w B 0=0 := by
  simp [mobiusArg]

theorem mobiusArg_one (w B : K) (hw1 : w ≠ 1) :
    mobiusArg w B 1=w/pKernel w := by
  unfold mobiusArg
  simp only [one_mul,mul_one]
  have hden : B+pKernel w+B=pKernel w := by
    rw [add_comm B (pKernel w),add_assoc,add_self_charTwo,add_zero]
  have hnum : B+pKernel w+(B+phiKernel w)=w := by
    rw [phiKernel_add_p w hw1]
    calc
      _ = (B+B)+(pKernel w+pKernel w)+w := by ring
      _ = _ := by rw [add_self_charTwo,add_self_charTwo,zero_add,zero_add]
  rw [hden,hnum]

/-- Completion in x introduces no net term: x=0 has weight zero,
while the x=1 term is independent of b and dies by orthogonality. -/
theorem offReducedC_mobius (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1) :
    offReducedC χ=mobiusTotal χ := by
  classical
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  unfold offReducedC mobiusTotal mobiusComplete
  apply Finset.sum_congr rfl
  intro w hw
  have hw1 := (Finset.mem_filter.mp hw).2.2
  rw [Finset.sum_comm]
  have he : (∑ b : K, ∑ r ∈ (puncturedK : Finset K),
        χ (w*r/(r+1))*(χ b)^2*χ (offNumer w r b/offDen w r b))=
      ∑ b : K, χ w*(χ b)^2*
        (∑ x ∈ (puncturedK : Finset K), χ (mobiusArg w (b^2+b) x)) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    calc
      _ = ∑ r ∈ (puncturedK : Finset K),
          (fun x => χ w*(χ b)^2*χ (mobiusArg w (b^2+b) x)) (r/(1+r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr1 := (Finset.mem_filter.mp hr).2.2
        have h : w*r/(r+1)=w*(r/(r+1)) := by ring
        rw [h,hmul w (r/(r+1))]
        calc
          _ = χ w*(χ b)^2*χ ((r/(r+1))*(offNumer w r b/offDen w r b)) := by
            rw [hmul]; ring
          _ = _ := by rw [off_mobius_arg w r b hw1 hr1]
      _ = _ := punctured_mobius_sum (fun x => χ w*(χ b)^2*χ (mobiusArg w (b^2+b) x))
  rw [he]
  have hcomplete : ∀ b : K,
      (∑ x ∈ (puncturedK : Finset K), χ (mobiusArg w (b^2+b) x))=
        (∑ x : K, χ (mobiusArg w (b^2+b) x))-χ (w/pKernel w) := by
    intro b
    unfold puncturedK
    rw [sum_remove_zero_one,mobiusArg_zero,mobiusArg_one w _ hw1,hχ0,sub_zero]
  simp_rw [hcomplete,mul_sub]
  rw [Finset.sum_sub_distrib]
  have hzero :
      (∑ b : K, χ w*(χ b)^2*χ (w/pKernel w))=0 := by
    calc
      _ = (χ w*χ (w/pKernel w))*(∑ b : K, (χ b)^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [cubic_character_square_sum_zero χ hmul hcube c hc hn,mul_zero]
  rw [hzero,sub_zero]

/-- The complete Möbius kernel for B nonzero, including both
degenerate parameters B+p=0 and B+phi=0. -/
theorem mobiusComplete_nonzero (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (w B : K) (hB : B ≠ 0) :
    mobiusComplete χ w B=χ (1+pKernel w/B)*kernelJ χ (phiKernel w/B) := by
  classical
  let a := B+pKernel w
  let b := B+phiKernel w
  have haform : 1+pKernel w/B=a/B := by dsimp [a]; field_simp [hB] <;> ring
  rw [haform]
  unfold mobiusComplete mobiusArg
  change (∑ x : K, χ (x*(a+b*x)/(a+B*x)))=_
  by_cases ha : a=0
  · rw [ha,zero_div,hχ0,zero_mul]
    have he : (∑ x : K, χ (x*(0+b*x)/(0+B*x)))=
        ∑ x : K, χ ((b/B)*x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x=0
      · simp [hx,hχ0]
      · congr 1
        field_simp [hB,hx] <;> ring
    rw [he]
    simp_rw [hmul (b/B)]
    rw [← Finset.mul_sum]
    obtain ⟨c,hc,hn⟩ := hχnontrivial
    rw [multiplicative_sum_zero χ hmul c hc hn,mul_zero]
  · by_cases hb : b=0
    · have hscale : a/B ≠ 0 := div_ne_zero ha hB
      have hphi : phiKernel w/B=1 := by
        have hh : B+phiKernel w=0 := hb
        apply (div_eq_iff hB).mpr
        rw [one_mul]
        linear_combination hh-B*two_zero_mc (K:=K)
      rw [hphi,kernelJ_one χ hχ0 hmul hcube hχnontrivial,hb]
      calc
        _ = ∑ z : K, χ (((a/B)*z*(a+0*((a/B)*z)))/(a+B*((a/B)*z))) :=
          (Equiv.sum_comp (scaleEquivGC (a/B) hscale)
            (fun x : K => χ (x*(a+0*x)/(a+B*x)))).symm
        _ = ∑ z : K, χ (a/B)*χ (z/(1+z)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← hmul]
          congr 1
          have hd : a+B*(a/B*z)=a*(1+z) := by field_simp [hB] <;> ring
          rw [hd]
          by_cases hz : 1+z=0
          · simp [hz]
          · field_simp [ha,hB,hz] <;> ring
        _ = _ := by rw [← Finset.mul_sum,ratio_character_sum χ hχ0 hmul hcube hχnontrivial]
    · have hscale : a/b ≠ 0 := div_ne_zero ha hb
      have he :
          (∑ x : K, χ (x*(a+b*x)/(a+B*x)))=
            ∑ z : K, χ (a/B)*χ (z*(z+1)/(z+b/B)) := by
        calc
          _ = ∑ z : K, χ (((a/b)*z*(a+b*((a/b)*z)))/(a+B*((a/b)*z))) :=
            (Equiv.sum_comp (scaleEquivGC (a/b) hscale)
              (fun x : K => χ (x*(a+b*x)/(a+B*x)))).symm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro z _
            rw [← hmul]
            congr 1
            have hd : a+B*(a/b*z)=(a*B/b)*(z+b/B) := by
              field_simp [hB,hb] <;> ring
            rw [hd]
            by_cases hz : z+b/B=0
            · simp [hz]
            · field_simp [ha,hB,hb,hz] <;> ring
      rw [he,← Finset.mul_sum,← kernelJ_complete χ hχ0]
      have hparam : b/B=phiKernel w/B+1 := by dsimp [b]; field_simp [hB] <;> ring
      rw [hparam,kernelJ_translate χ hχ0]

theorem mobiusComplete_zero (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (w : K) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    mobiusComplete χ w 0=gaussSumK χ ψ*χ w := by
  classical
  have hp := pKernel_ne_zero w hw0 hw1
  have hw2 := pow_ne_zero 2 hw0
  have he : ∀ x : K, mobiusArg w 0 (x/w^2)=x*(x+1)/(w^2) := by
    intro x
    unfold mobiusArg
    rw [phiKernel_mul_p]
    field_simp [hp,hw0] <;> ring
  unfold mobiusComplete
  calc
    _ = ∑ x : K, χ (mobiusArg w 0 (x/w^2)) := by
      have h := Equiv.sum_comp (scaleEquivGC (1/w^2) (div_ne_zero one_ne_zero hw2))
        (fun x : K => χ (mobiusArg w 0 x))
      have hh : ∀ x : K, (1/w^2)*x=x/w^2 := by intro x; ring
      simpa only [scaleEquivGC,Equiv.coe_fn_mk,hh] using h.symm
    _ = _ := by
      simp_rw [he,cubic_character_div χ hχ0 hmul hcube,
        show ∀ x : K, x*(x+1)=x^2+x by intro x; ring]
      rw [← Finset.sum_mul,artinSchreier_character_gauss χ ψ hmul hχnontrivial
        hzero hadd hsquare hψnontrivial,pow_two w,hmul w w]
      have h4 := character_four_eq χ hχ0 hmul hcube w
      calc
        _ = gaussSumK χ ψ*(χ w)^4 := by ring
        _ = _ := by rw [h4]

/-- Separating B=0 means b=0 or b=1. The first has zero character
weight and the second gives exactly -G after summing w. -/
theorem mobiusTotal_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1) :
    mobiusTotal χ=rawD χ-gaussSumK χ ψ := by
  classical
  let G := gaussSumK χ ψ
  let F : K → K → ℂ := fun w b =>
    χ w*(χ b)^2*mobiusComplete χ w (b^2+b)
  have hχ1 := cubic_character_one χ hcube
  have he : mobiusTotal χ=
      (∑ w ∈ (puncturedK : Finset K), ∑ b ∈ (puncturedK : Finset K), F w b)+
      (∑ w ∈ (puncturedK : Finset K), G*(χ w)^2) := by
    unfold mobiusTotal
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hw).2
    have h := sum_remove_zero_one (F w)
    change (∑ b ∈ (puncturedK : Finset K), F w b)=(∑ b : K, F w b)-F w 0-F w 1 at h
    have h0 : F w 0=0 := by simp [F,hχ0]
    have h1 : F w 1=G*(χ w)^2 := by
      dsimp [F,G]
      rw [one_pow,add_self_charTwo,hχ1,one_pow,mul_one,
        mobiusComplete_zero χ ψ hχ0 hmul hcube hχnontrivial hzero hadd hsquare
          hψnontrivial w hw0 hw1]
      ring
    rw [h0,h1,sub_zero] at h
    change (∑ b : K, F w b)=_
    linear_combination -h
  rw [he]
  have hmain : (∑ w ∈ (puncturedK : Finset K), ∑ b ∈ (puncturedK : Finset K), F w b)=rawD χ := by
    unfold rawD DDomain
    have hset : Finset.univ.filter (fun p : K × K =>
      p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1)=
      (puncturedK : Finset K) ×ˢ (puncturedK : Finset K) := by
      ext p
      simp [puncturedK,and_assoc]
    rw [hset,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨hb0,hb1⟩ := (Finset.mem_filter.mp hb).2
    have hB : b^2+b ≠ 0 := by
      rw [show b^2+b=b*(b+1) by ring]
      exact mul_ne_zero hb0 (add_one_ne_zero_charTwo hb1)
    dsimp [F,DFrequency]
    rw [mobiusComplete_nonzero χ hχ0 hmul hcube hχnontrivial w (b^2+b) hB]
    ring
  rw [hmain,← Finset.mul_sum]
  obtain ⟨c,hc,hn⟩ := hχnontrivial
  have ho : (∑ w ∈ (puncturedK : Finset K), (χ w)^2)= -1 := by
    unfold puncturedK
    rw [sum_remove_zero_one (fun w : K => (χ w)^2),
      cubic_character_square_sum_zero χ hmul hcube c hc hn]
    simp [hχ0,hχ1]
  rw [ho]
  dsimp [G]
  ring

end MobiusCompletion
end ApnRigidity
