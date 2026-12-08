import ApnRigidity.SelfDualFourier
import ApnRigidity.QuinticEulerTrace

open scoped BigOperators Classical

namespace ApnRigidity

section FourierMellin
variable {K Z : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype Z]

/-- The extension trace, written first for arbitrary finite coordinate
maps. In the application these are the actual trace, norm and second
elementary coefficient, transported through the base embedding. -/
noncomputable def coefficientTrace (ψ ε η : K → ℂ) (T N E : Z → K) (d : K) : ℂ :=
  ∑ z : Z, η (N z)*ε (T z)*ψ (E z+d*T z)

/-- The weighted distribution of the nonzero norm divided by 1+trace.
Both exclusions are explicit; no value of J at zero is used. -/
noncomputable def normTraceWeighted (ψ ν J : K → ℂ) (T N E : Z → K) : ℂ :=
  ∑ z : Z, if N z≠0 ∧ 1+T z≠0 then
    ν (1+T z)*ψ (E z+(1+T z))*J (N z/(1+T z)) else 0

/-- In an inverse character pair, division by a nonzero argument
is multiplication by the inverse character. -/
theorem inverseCharacter_div (η ηi : K → ℂ)
    (hη : IsInverseCharacterPair η ηi) (a b : K) (hb : b≠0) :
    η (a/b)=η a*ηi b := by
  obtain ⟨_,_,hm,_,hi⟩ := hη
  have hn : η b≠0 := by
    intro hz
    have h := hi b hb
    rw [hz,zero_mul] at h
    norm_num at h
  apply mul_right_cancel₀ hn
  rw [← hm,div_mul_cancel₀ _ hb,mul_assoc,mul_comm (ηi b),hi b hb,mul_one]

/-- The single trace constraint Fourier calculation, prior to
Mellin inversion. This derives the cubic-twist index and the
refinement phase exactly, including the zero-trace boundaries. -/
theorem coefficientTrace_pair (ψ ε η ηi ν : K → ℂ) (T N E : Z → K)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1) :
    (∑ d : K, ψ d*coefficientTrace ψ ε η T N E d*
      refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*ν x) d)=
      (Fintype.card K : ℂ)*ε 1*normTraceWeighted ψ ν η T N E := by
  classical
  let f : Z → K → ℂ := fun z u =>
    η (N z)*ε (T z)*ψ (E z)*(ηi u*ν u*(ε u*ψ u))
  have hphase : ∀ z : Z, ∀ u d : K,
      ψ d*(η (N z)*ε (T z)*ψ (E z+d*T z))*
        (ηi u*ν u*(ε u*ψ u)*ψ (d*u))=
      f z u*ψ (d*(1+T z+u)) := by
    intro z u d
    unfold f
    rw [mul_add,mul_add,mul_one,hadd,hadd,hadd]
    ring
  have hexpand :
      (∑ d : K, ψ d*coefficientTrace ψ ε η T N E d*
        refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*ν x) d)=
      ∑ z : Z, ∑ u : K, ∑ d : K, f z u*ψ (d*(1+T z+u)) := by
    unfold coefficientTrace refinementA
    simp only [Finset.mul_sum,Finset.sum_mul]
    -- Normalize the two inner sums before moving the outer Fourier index.
    have hswap : (∑ d : K, ∑ u : K, ∑ z : Z,
        ψ d * (η (N z) * ε (T z) * ψ (E z + d*T z)) *
          (ηi u * ν u * (ε u * ψ u) * ψ (d*u))) =
        ∑ z : Z, ∑ u : K, ∑ d : K, f z u * ψ (d*(1+T z+u)) := by
      calc
        _ = ∑ d : K, ∑ z : Z, ∑ u : K,
            ψ d * (η (N z) * ε (T z) * ψ (E z + d*T z)) *
              (ηi u * ν u * (ε u * ψ u) * ψ (d*u)) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.sum_comm]
        _ = ∑ z : Z, ∑ d : K, ∑ u : K,
            ψ d * (η (N z) * ε (T z) * ψ (E z + d*T z)) *
              (ηi u * ν u * (ε u * ψ u) * ψ (d*u)) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro d _
          exact hphase z u d
    first | exact hswap | rw [Finset.sum_comm]; exact hswap | 
      apply Eq.trans _ hswap
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
  rw [hexpand]
  unfold normTraceWeighted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hu : ∀ u : K, 1+T z+u=0 ↔ u=1+T z := by
    intro u
    constructor
    · intro h
      have hh := congrArg (fun x : K => x+(1+T z)) h
      change (1+T z+u)+(1+T z)=0+(1+T z) at hh
      rw [zero_add,add_comm (1+T z) u,add_assoc,add_self_charTwo,add_zero] at hh
      exact hh
    · rintro rfl
      exact add_self_charTwo _
  have hinner : ∀ u : K,
      (∑ d : K, f z u*ψ (d*(1+T z+u)))=
      if u=1+T z then (Fintype.card K : ℂ)*f z u else 0 := by
    intro u
    rw [← Finset.mul_sum]
    have he : (∑ d : K, ψ (d*(1+T z+u)))=
        ∑ d : K, ψ ((1+T z+u)*d) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_comm d]
    rw [additive_sum_diagonal ψ hzero hadd hn,hu]
    by_cases h : u=1+T z <;> simp [h,mul_comm]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  -- Pointwise completion is used below rather than dividing by epsilon.
  let u := 1+T z
  have hT : T z=1+u := by
    dsimp [u]
    rw [← add_assoc,add_self_charTwo,zero_add]
  have hεphase : ε (T z)*(ε u*ψ u)=ε 1*ψ u := by
    rw [hT,hε.2,one_mul]
    have hsq := refinement_square ψ ε hε hzero hadd hsquare u
    have hp : (ψ u)^2=1 := by rw [pow_two,← hadd,add_self_charTwo,hzero]
    calc
      _=ε 1*(ε u)^2*(ψ u)^2 := by ring
      _=_ := by rw [hsq,hp,mul_one]
  change (Fintype.card K : ℂ)*f z u=
    (Fintype.card K : ℂ)*ε 1*
      (if N z≠0 ∧ u≠0 then ν u*ψ (E z+u)*η (N z/u) else 0)
  by_cases hN : N z=0
  · simp [f,hN,hη.1]
  · by_cases hU : u=0
    · simp [f,hU,hη.2.1]
    · rw [if_pos ⟨hN,hU⟩,inverseCharacter_div η ηi hη _ _ hU,hadd]
      unfold f
      calc
        _=(Fintype.card K : ℂ)*(η (N z)*ψ (E z)*ηi u*ν u)*
          (ε (T z)*(ε u*ψ u)) := by ring
        _=_ := by rw [hεphase]; ring

/-- Multiplicative Fourier inversion on the actual nonzero
field elements. The finite family is specified by its ordinary
character orthogonality; no identity about J is assumed. -/
theorem mellin_inversion_sum {I : Type*} [Fintype I]
    (η ηi : I → K → ℂ) (J : K → ℂ)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ i : I, η i a*ηi i b)=if a=b then (Fintype.card K : ℂ)-1 else 0)
    (a : K) (ha : a≠0) :
    (∑ i : I, mellinTransform (ηi i) J*η i a)=
      ((Fintype.card K : ℂ)-1)*J a := by
  classical
  unfold mellinTransform
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he : (∑ b ∈ Finset.univ.filter (fun b : K => b≠0),
      ∑ i : I, ηi i b*J b*η i a)=
      ∑ b ∈ Finset.univ.filter (fun b : K => b≠0),
        (if a=b then (Fintype.card K : ℂ)-1 else 0)*J b := by
    apply Finset.sum_congr rfl
    intro b hb
    calc
      _=∑ i : I, (η i a*ηi i b)*J b := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=_ := by rw [← Finset.sum_mul,horth a b ha (Finset.mem_filter.mp hb).2]
  rw [he]
  have hf : (∑ b ∈ Finset.univ.filter (fun b : K => b≠0),
      (if a=b then (Fintype.card K : ℂ)-1 else 0)*J b)=
      ∑ b ∈ Finset.univ.filter (fun b : K => b≠0),
        if b=a then ((Fintype.card K : ℂ)-1)*J a else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b=a
    · subst b
      simp
    · simp [h,Ne.symm h]
  rw [hf]
  simp [ha]

theorem normTraceWeighted_mellin {I : Type*} [Fintype I]
    (ψ ν J : K → ℂ) (T N E : Z → K) (η ηi : I → K → ℂ)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ i : I, η i a*ηi i b)=if a=b then (Fintype.card K : ℂ)-1 else 0) :
    (∑ i : I, mellinTransform (ηi i) J*normTraceWeighted ψ ν (η i) T N E)=
      ((Fintype.card K : ℂ)-1)*normTraceWeighted ψ ν J T N E := by
  classical
  unfold normTraceWeighted
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : N z≠0 ∧ 1+T z≠0
  · simp only [if_pos hz]
    have hne := div_ne_zero hz.1 hz.2
    let a := N z/(1+T z)
    let c := ν (1+T z)*ψ (E z+(1+T z))
    change (∑ i : I, mellinTransform (ηi i) J*(c*η i a))=
      ((Fintype.card K : ℂ)-1)*(c*J a)
    calc
      _=∑ i : I, c*(mellinTransform (ηi i) J*η i a) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=_ := by rw [← Finset.mul_sum,mellin_inversion_sum η ηi J horth a hne]; ring
  · simp [hz]

/-- Equation (5) of section 81 in a denominator-free form.
The hypotheses are only the refinement and inverse character laws
and the usual finite multiplicative-character orthogonality. -/
theorem normTraceWeighted_fourier_mellin {I : Type*} [Fintype I]
    (ψ ε ν J : K → ℂ) (T N E : Z → K) (η ηi : I → K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ i, IsInverseCharacterPair (η i) (ηi i))
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ i : I, η i a*ηi i b)=if a=b then (Fintype.card K : ℂ)-1 else 0) :
    (∑ i : I, mellinTransform (ηi i) J*
      (∑ d : K, ψ d*coefficientTrace ψ ε (η i) T N E d*
        refinementA ψ (fun x => ε x*ψ x) (fun x => ηi i x*ν x) d))=
      (Fintype.card K : ℂ)*ε 1*((Fintype.card K : ℂ)-1)*
        normTraceWeighted ψ ν J T N E := by
  classical
  have he : (∑ i : I, mellinTransform (ηi i) J*
      (∑ d : K, ψ d*coefficientTrace ψ ε (η i) T N E d*
        refinementA ψ (fun x => ε x*ψ x) (fun x => ηi i x*ν x) d))=
      (Fintype.card K : ℂ)*ε 1*
        (∑ i : I, mellinTransform (ηi i) J*normTraceWeighted ψ ν (η i) T N E) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coefficientTrace_pair ψ ε (η i) (ηi i) ν T N E hε (hη i)
      hzero hadd hsquare hn]
    ring
  rw [he,normTraceWeighted_mellin ψ ν J T N E η ηi horth]
  ring

end FourierMellin
end ApnRigidity
