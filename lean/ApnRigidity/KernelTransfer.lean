import ApnRigidity.CompleteTransfer

open scoped BigOperators Classical

namespace ApnRigidity

section KernelTransfer
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- The actual pairs (w,b) in F(k), with k=γ², of §84(3). -/
def kernelCondition (γ : K) (p : K × K) : Prop :=
  p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧
  γ^2*(p.2^2+p.2)=p.1^3/(1+p.1)^2

noncomputable def kernelDomain (γ : K) : Finset (K × K) :=
  Finset.univ.filter (kernelCondition γ)

noncomputable def kernelRestricted (γ : K) : Finset (K × K) :=
  (kernelDomain γ).filter (fun p => p.1 ≠ γ)

@[simp] theorem mem_kernelDomain (γ : K) (p : K × K) :
    p ∈ kernelDomain γ ↔ kernelCondition γ p := by
  simp [kernelDomain]

@[simp] theorem mem_kernelRestricted (γ : K) (p : K × K) :
    p ∈ kernelRestricted γ ↔ kernelCondition γ p ∧ p.1 ≠ γ := by
  simp [kernelRestricted]

def kernelWeight (χ : K → ℂ) (γ : K) (p : K × K) : ℂ :=
  (χ (p.2*p.1*(p.1+γ)))^2

noncomputable def kernelF (χ : K → ℂ) (γ : K) : ℂ :=
  ∑ p ∈ kernelDomain γ, kernelWeight χ γ p

def kernelCoordinate (γ : K) (p : K × K) : K × K :=
  (p.1,γ*(p.1+1)*p.2)

/-- The equation obtained by setting y=γ(w+1)b. -/
theorem kernel_curve_equation (γ w b : K) (hw1 : w ≠ 1) :
    γ^2*(b^2+b)=w^3/(1+w)^2 ↔
      (γ*(w+1)*b)^2+γ*(w+1)*(γ*(w+1)*b)=w^3 := by
  have hd : (1+w)^2 ≠ 0 := pow_ne_zero 2
    (by simpa only [add_comm] using add_one_ne_zero_charTwo hw1)
  rw [eq_div_iff hd, show γ^2*(b^2+b)*(1+w)^2 =
    (γ*(w+1)*b)^2+γ*(w+1)*(γ*(w+1)*b) by ring]

/-- Omitting the source coordinate w=γ removes only terms of weight zero. -/
theorem kernelF_restrict (χ : K → ℂ) (hχ0 : χ 0=0) (γ : K) :
    kernelF χ γ=∑ p ∈ kernelRestricted γ, kernelWeight χ γ p := by
  unfold kernelF
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have he : p.1=γ := by
    by_contra hn
    exact hnot ((mem_kernelRestricted γ p).mpr
      ⟨(mem_kernelDomain γ p).mp hp,hn⟩)
  simp [kernelWeight,he,add_self_charTwo,hχ0]

/-- The substitution y=γ(w+1)b is a weight-preserving bijection between
the restricted kernel domain and the polynomial source set. -/
theorem kernel_coordinate_sum (χ : K → ℂ) (γ : K) (hγ : γ ≠ 0) :
    (∑ p ∈ kernelRestricted γ, kernelWeight χ γ p) =
      ∑ p ∈ doublingSource γ, sourceWeight χ γ p := by
  classical
  apply Finset.sum_bij (fun p _ => kernelCoordinate γ p)
  · intro p hp
    obtain ⟨⟨hw,hw1,_,_,he⟩,hwγ⟩ := (mem_kernelRestricted γ p).mp hp
    exact (mem_doublingSource _ _).mpr
      ⟨hw,hw1,hwγ,(kernel_curve_equation γ p.1 p.2 hw1).mp he⟩
  · intro p hp p' hp' he
    have hfirst : p.1=p'.1 := by
      have hh := congrArg (fun z : K × K => z.1) he
      exact hh
    have hsnd := congrArg Prod.snd he
    change γ*(p.1+1)*p.2=γ*(p'.1+1)*p'.2 at hsnd
    rw [← hfirst] at hsnd
    have hw1 := ((mem_kernelRestricted γ p).mp hp).1.2.1
    have hd := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
    exact Prod.ext hfirst (mul_left_cancel₀ hd hsnd)
  · intro p hp
    obtain ⟨hw,hw1,hwγ,hc⟩ := (mem_doublingSource γ p).mp hp
    let d := γ*(p.1+1)
    let b := p.2/d
    have hd : d ≠ 0 := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
    have hdb : d*b=p.2 := by
      dsimp [b]
      field_simp [hd] <;> ring
    have hb0 : b ≠ 0 := by
      intro he
      have hy : p.2=0 := by simpa [he] using hdb.symm
      have hz : p.1^3=0 := by simpa [hy] using hc.symm
      exact (pow_ne_zero 3 hw) hz
    have hb1 : b ≠ 1 := by
      intro he
      have hy : p.2=d := by simpa [he] using hdb.symm
      have hz : p.1^3=0 := by
        calc
          _ = p.2^2+γ*(p.1+1)*p.2 := hc.symm
          _ = d^2+d^2 := by rw [hy]; dsimp [d]; ring
          _ = 0 := add_self_charTwo _
      exact (pow_ne_zero 3 hw) hz
    have he : γ^2*(b^2+b)=p.1^3/(1+p.1)^2 := by
      apply (kernel_curve_equation γ p.1 b hw1).mpr
      change (d*b)^2+d*(d*b)=p.1^3
      rw [hdb]
      exact hc
    refine ⟨(p.1,b),(mem_kernelRestricted γ _).mpr
      ⟨⟨hw,hw1,hb0,hb1,he⟩,hwγ⟩,?_⟩
    exact Prod.ext rfl hdb
  · intro p hp
    have hw1 := ((mem_kernelRestricted γ p).mp hp).1.2.1
    have hd := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
    have he : p.2*p.1*(p.1+γ) =
        (γ*(p.1+1)*p.2)*(p.1*(p.1+γ)/(γ*(p.1+1))) := by
      field_simp [hd,hγ,add_one_ne_zero_charTwo hw1] <;> ring
    change (χ (p.2*p.1*(p.1+γ)))^2 =
      (χ ((γ*(p.1+1)*p.2)*(p.1*(p.1+γ)/(γ*(p.1+1)))))^2
    rw [he]

/-- Full identity §84(6), with k=γ². Every sum is over an actual
finite domain of pairs. No assertion about a complete character sum
or its fibre multiplicities is taken as a hypothesis. -/
theorem kernelF_weighted_transfer (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (γ : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    kernelF χ γ =
      ∑ t ∈ doublingTarget γ, (1+ψ (t.1/γ^2))*χ (t.1*t.2) := by
  rw [kernelF_restrict χ hχ0 γ,kernel_coordinate_sum χ γ hγ]
  exact complete_doubling_transfer χ ψ hmul hcube hzero hadd hsquare
    hnontrivial γ hγ hγ1

end KernelTransfer
end ApnRigidity
