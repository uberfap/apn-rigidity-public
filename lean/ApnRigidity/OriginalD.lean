import ApnRigidity.KernelMellin

open scoped BigOperators Classical

namespace ApnRigidity

section OriginalD
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def DDomain : Finset (K × K) :=
  Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1)

@[simp] theorem mem_DDomain (p : K × K) :
    p ∈ (DDomain : Finset (K × K)) ↔ p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  simp [DDomain]

def DFrequency (p : K × K) : K := phiKernel p.1/(p.2^2+p.2)

noncomputable def DParam (p : K × K) : K :=
  (Equiv.ofBijective (fun x : K => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩).symm (DFrequency p)

theorem DParam_square (p : K × K) : (DParam p)^2=DFrequency p := by
  unfold DParam
  let e : K ≃ K := Equiv.ofBijective (fun x : K => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  change e (e.symm (DFrequency p))=DFrequency p
  exact e.apply_symm_apply (DFrequency p)

theorem DFrequency_nonzero (p : K × K) (hp : p ∈ DDomain) :
    DFrequency p ≠ 0 := by
  obtain ⟨hw,hw1,hb,hb1⟩ := (mem_DDomain p).mp hp
  have hw' : 1+p.1 ≠ 0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hw1
  have hb' : p.2^2+p.2 ≠ 0 := by
    rw [show p.2^2+p.2=p.2*(p.2+1) by ring]
    exact mul_ne_zero hb (add_one_ne_zero_charTwo hb1)
  exact div_ne_zero (div_ne_zero (pow_ne_zero 3 hw) (pow_ne_zero 2 hw')) hb'

theorem DParam_nonzero (p : K × K) (hp : p ∈ DDomain) :
    DParam p ≠ 0 := by
  intro h
  have he := DParam_square p
  rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact DFrequency_nonzero p hp he.symm

theorem kernelDomain_fibre (γ : K) :
    kernelDomain γ=(DDomain : Finset (K × K)).filter (fun p => DParam p=γ) := by
  classical
  ext p
  rw [mem_kernelDomain,Finset.mem_filter,mem_DDomain]
  unfold kernelCondition
  constructor
  · rintro ⟨hw,hw1,hb,hb1,he⟩
    refine ⟨⟨hw,hw1,hb,hb1⟩,?_⟩
    apply eq_of_square_eq_charTwo
    rw [DParam_square]
    have hb' : p.2^2+p.2 ≠ 0 := by
      rw [show p.2^2+p.2=p.2*(p.2+1) by ring]
      exact mul_ne_zero hb (add_one_ne_zero_charTwo hb1)
    unfold DFrequency phiKernel
    apply (div_eq_iff hb').mpr
    exact he.symm
  · rintro ⟨⟨hw,hw1,hb,hb1⟩,he⟩
    refine ⟨hw,hw1,hb,hb1,?_⟩
    have hh := DParam_square p
    rw [he] at hh
    have hb' : p.2^2+p.2 ≠ 0 := by
      rw [show p.2^2+p.2=p.2*(p.2+1) by ring]
      exact mul_ne_zero hb (add_one_ne_zero_charTwo hb1)
    unfold DFrequency phiKernel at hh
    rw [hh]
    exact div_mul_cancel₀ _ hb'

noncomputable def rawD (χ : K → ℂ) : ℂ :=
  ∑ p ∈ (DDomain : Finset (K × K)),
    χ p.1*(χ p.2)^2*χ (1+pKernel p.1/(p.2^2+p.2))*kernelJ χ (DFrequency p)

/-- The character weight in (2) equals the grouped weight in (3),
including the zero-weight w=gamma case. -/
theorem D_weight_eq (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (p : K × K) (hp : p ∈ DDomain) :
    χ p.1*(χ p.2)^2*χ (1+pKernel p.1/(p.2^2+p.2))=
      kernelWeight χ (DParam p) p := by
  obtain ⟨hw,hw1,hb,hb1⟩ := (mem_DDomain p).mp hp
  let γ := DParam p
  have hγ : γ^2=DFrequency p := DParam_square p
  have hw' : 1+p.1 ≠ 0 := by simpa only [add_comm] using add_one_ne_zero_charTwo hw1
  have hb' : p.2^2+p.2 ≠ 0 := by
    rw [show p.2^2+p.2=p.2*(p.2+1) by ring]
    exact mul_ne_zero hb (add_one_ne_zero_charTwo hb1)
  have he : p.1*(1+pKernel p.1/(p.2^2+p.2))=(p.1+γ)^2/p.1 := by
    have hh : γ^2/p.1^2=pKernel p.1/(p.2^2+p.2) := by
      rw [hγ]
      unfold DFrequency phiKernel pKernel
      field_simp [hw,hw',hb'] <;> ring
    rw [← hh,square_add_charTwo]
    field_simp [hw] <;> ring
  calc
    _ = χ (p.1*(1+pKernel p.1/(p.2^2+p.2)))*(χ p.2)^2 := by rw [hmul]; ring
    _ = _ := by
      rw [he,cubic_character_div χ hχ0 hmul hcube]
      unfold kernelWeight
      change χ ((p.1+γ)^2)*(χ p.1)^2*(χ p.2)^2=
        (χ (p.2*p.1*(p.1+γ)))^2
      rw [pow_two (p.1+γ),hmul (p.1+γ) (p.1+γ),
        hmul (p.2*p.1) (p.1+γ),hmul p.2 p.1]
      ring

/-- The original D of equation (2) is exactly the grouped kernel
of equation (3), by a genuine finite-fibre partition. -/
theorem rawD_grouped (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) :
    rawD χ=groupedD χ := by
  classical
  let T : Finset K := Finset.univ.filter (fun γ : K => γ ≠ 0)
  let f : K × K → ℂ := fun p => kernelJ χ ((DParam p)^2)*kernelWeight χ (DParam p) p
  have hmap : ∀ p ∈ (DDomain : Finset (K × K)), DParam p ∈ T := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,DParam_nonzero p hp⟩
  calc
    rawD χ=∑ p ∈ (DDomain : Finset (K × K)), f p := by
      unfold rawD
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [f]
      rw [D_weight_eq χ hχ0 hmul hcube p hp,DParam_square,mul_comm]
    _ = ∑ γ ∈ T, ∑ p ∈ DDomain.filter (fun p => DParam p=γ), f p :=
      (Finset.sum_fiberwise_of_maps_to hmap f).symm
    _ = groupedD χ := by
      unfold groupedD
      apply Finset.sum_congr rfl
      intro γ _
      unfold kernelF
      rw [Finset.mul_sum,kernelDomain_fibre]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [f]
      rw [(Finset.mem_filter.mp hp).2]

theorem rawD_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    rawD χ=(Fintype.card K : ℂ)*gaussSumK χ ψ+
      4*gaussSumK χ ψ-4*(Fintype.card K : ℂ) := by
  rw [rawD_grouped χ hχ0 hmul hcube,groupedD_value χ ψ hχ0 hmul hcube hχnontrivial
    hzero hadd hsquare hψnontrivial ω hω]

end OriginalD
end ApnRigidity
