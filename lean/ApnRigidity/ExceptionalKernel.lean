import ApnRigidity.PolynomialBoundary

open scoped BigOperators Classical

namespace ApnRigidity

section ExceptionalKernel
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_ek : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

/-- The singular parameter k=1 is an Artin–Schreier parametrization,
rather than an instance of the nonsingular doubling formula. -/
theorem exceptional_as_equation (w b : K) (hw1 : w ≠ 1) :
    b^2+b=w^3/(1+w)^2 ↔
      (b+w/(1+w))^2+(b+w/(1+w))=w := by
  have hd : 1+w ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hw1
  have h₂ : (2 : K) = 0 := two_zero_ek
  have hf : (w/(1+w))^2+w/(1+w)=w/(1+w)^2 := by
    calc
      _ = (w^2+w*(1+w))/(1+w)^2 := by field_simp [hd] <;> ring
      _ = _ := by
        have h : w^2+w*(1+w)=w := by linear_combination w^2*h₂
        rw [h]
  have hs : (b+w/(1+w))^2+(b+w/(1+w))=
      b^2+b+w/(1+w)^2 := by
    rw [square_add_charTwo]
    calc
      _ = b^2+b+((w/(1+w))^2+w/(1+w)) := by ring
      _ = _ := by rw [hf]
  have hc : w^3/(1+w)^2+w/(1+w)^2=w := by
    have hh : w^3+w=w*(1+w)^2 := by linear_combination -(w^2)*h₂
    rw [← add_div,hh]
    field_simp [hd]
  rw [hs]
  constructor
  · intro h
    rw [h,hc]
  · intro h
    linear_combination h-hc

def exceptionalW (z : K) : K := z^2+z

def exceptionalB (z : K) : K :=
  z+exceptionalW z/(1+exceptionalW z)

def exceptionalPair (z : K) : K × K :=
  (exceptionalW z,exceptionalB z)

def exceptionalZ (p : K × K) : K :=
  p.2+p.1/(1+p.1)

noncomputable def exceptionalDomain : Finset K :=
  Finset.univ.filter (fun z : K => exceptionalW z ≠ 0 ∧ exceptionalW z ≠ 1)

theorem exceptionalPair_left (z : K) :
    exceptionalZ (exceptionalPair z)=z := by
  unfold exceptionalZ exceptionalPair exceptionalB
  change z+exceptionalW z/(1+exceptionalW z)+
    exceptionalW z/(1+exceptionalW z)=z
  rw [add_assoc,add_self_charTwo,add_zero]

theorem exceptionalB_product (z : K) (hz : exceptionalW z ≠ 1) :
    exceptionalB z*(1+exceptionalW z)=z^3 := by
  have hd : 1+exceptionalW z ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hz
  have hh : z*(1+exceptionalW z)+exceptionalW z=z^3 := by
    unfold exceptionalW
    linear_combination (z^2+z)*(two_zero_ek (K:=K))
  unfold exceptionalB
  calc
    _ = z*(1+exceptionalW z)+exceptionalW z := by field_simp [hd] <;> ring
    _ = _ := hh

theorem exceptionalPair_mem (z : K) (hz : z ∈ exceptionalDomain) :
    exceptionalPair z ∈ kernelDomain (1 : K) := by
  have hwm : exceptionalW z ≠ 0 ∧ exceptionalW z ≠ 1 :=
    (Finset.mem_filter.mp hz).2
  obtain ⟨hw0,hw1⟩ := hwm
  have hd : 1+exceptionalW z ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hw1
  have hq : (exceptionalB z)^2+exceptionalB z=
      (exceptionalW z)^3/(1+exceptionalW z)^2 := by
    apply (exceptional_as_equation (exceptionalW z) (exceptionalB z) hw1).mpr
    have he := exceptionalPair_left z
    change exceptionalB z+exceptionalW z/(1+exceptionalW z)=z at he
    rw [he]
    rfl
  have hn := div_ne_zero (pow_ne_zero 3 hw0) (pow_ne_zero 2 hd)
  have hb0 : exceptionalB z ≠ 0 := by
    intro he
    apply hn
    simpa [he] using hq.symm
  have hb1 : exceptionalB z ≠ 1 := by
    intro he
    apply hn
    simpa [he,add_self_charTwo] using hq.symm
  apply (mem_kernelDomain 1 (exceptionalPair z)).mpr
  change exceptionalW z ≠ 0 ∧ exceptionalW z ≠ 1 ∧ exceptionalB z ≠ 0 ∧
    exceptionalB z ≠ 1 ∧ (1 : K)^2*((exceptionalB z)^2+exceptionalB z)=
      (exceptionalW z)^3/(1+exceptionalW z)^2
  exact ⟨hw0,hw1,hb0,hb1,by simpa only [one_pow,one_mul] using hq⟩

theorem exceptionalPair_right (p : K × K) (hp : p ∈ kernelDomain (1 : K)) :
    exceptionalPair (exceptionalZ p)=p ∧ exceptionalZ p ∈ exceptionalDomain := by
  obtain ⟨hw0,hw1,_,_,he⟩ := (mem_kernelDomain 1 p).mp hp
  have he' : p.2^2+p.2=p.1^3/(1+p.1)^2 := by
    simpa only [one_pow,one_mul] using he
  have hw : exceptionalW (exceptionalZ p)=p.1 :=
    (exceptional_as_equation p.1 p.2 hw1).mp he'
  have hb : exceptionalB (exceptionalZ p)=p.2 := by
    unfold exceptionalB
    rw [hw]
    unfold exceptionalZ
    rw [add_assoc,add_self_charTwo,add_zero]
  constructor
  · exact Prod.ext hw hb
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hw]; exact ⟨hw0,hw1⟩⟩

/-- At the singular parameter the original kernel weight becomes
the conjugate character of z²+z, without omitting any nonzero term. -/
theorem exceptionalPair_weight (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (z : K) (hz : z ∈ exceptionalDomain) :
    kernelWeight χ 1 (exceptionalPair z)=(χ (exceptionalW z))^2 := by
  obtain ⟨hw0,hw1⟩ := (Finset.mem_filter.mp hz).2
  have hz0 : z ≠ 0 := by
    intro he
    apply hw0
    simp [exceptionalW,he]
  have hp := exceptionalB_product z hw1
  have he : exceptionalB z*exceptionalW z*(exceptionalW z+1)=
      z^3*exceptionalW z := by
    calc
      _ = (exceptionalB z*(1+exceptionalW z))*exceptionalW z := by ring
      _ = _ := by rw [hp]
  change (χ (exceptionalB z*exceptionalW z*(exceptionalW z+1)))^2=_
  rw [he,hmul (z^3) (exceptionalW z),hcube z hz0,one_mul]

theorem kernelF_one_parametrization (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1) :
    kernelF χ (1 : K)=
      ∑ z ∈ (exceptionalDomain : Finset K), (χ (exceptionalW z))^2 := by
  classical
  unfold kernelF
  symm
  apply Finset.sum_bij (fun z _ => exceptionalPair z)
  · exact exceptionalPair_mem
  · intro z hz z' hz' he
    have hh := congrArg exceptionalZ he
    simpa only [exceptionalPair_left] using hh
  · intro p hp
    obtain ⟨h₁,h₂⟩ := exceptionalPair_right p hp
    exact ⟨exceptionalZ p,h₂,h₁⟩
  · intro z hz
    exact (exceptionalPair_weight χ hmul hcube z hz).symm

/-- The separate exceptional correction F(1)=G-2 in §84(5).
Here G is the actual Gauss sum, rather than a stipulated sign. -/
theorem kernelF_one (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω : K) (hω : ω^2+ω+1=0) :
    kernelF χ (1 : K)=gaussSumK χ ψ-2 := by
  let f : K → ℂ := fun x => (χ x)^2
  have hf0 : f 0=0 := by simp [f,hχ0]
  have hf1 : f 1=1 := by simp [f,cubic_character_one χ hcube]
  have hfm : ∀ a b, f (a*b)=f a*f b := by
    intro a b
    change (χ (a*b))^2=(χ a)^2*(χ b)^2
    rw [hmul,mul_pow]
  have hfn : ∃ c : K, c ≠ 0 ∧ f c ≠ 1 := by
    obtain ⟨c,hc,hn⟩ := hχnontrivial
    refine ⟨c,hc,?_⟩
    intro he
    change (χ c)^2=1 at he
    apply hn
    calc
      χ c=(χ c)^2*χ c := by rw [he,one_mul]
      _=(χ c)^3 := by ring
      _=1 := character_value_cube χ hmul hcube c hc
  rw [kernelF_one_parametrization χ hmul hcube]
  change (∑ z ∈ Finset.univ.filter (fun z : K => z^2+z ≠ 0 ∧ z^2+z ≠ 1),
    f (z^2+z))=_
  rw [as_restricted_sum f hf0 hf1 ω hω,
    artinSchreier_character_gauss f ψ hfm hfn hzero hadd hsquare hψnontrivial]
  have he : gaussSumK f ψ=gaussSumK χ ψ :=
    gaussSum_square_character χ ψ hmul hsquare
  rw [he]

end ExceptionalKernel
end ApnRigidity
