import ApnRigidity.FourierMellinInversion

open scoped BigOperators Classical

namespace ApnRigidity

section Distribution
variable {K Z : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype Z]

noncomputable def offDiagonalMoment (ψ ε η ηi ν : K → ℂ) : ℂ :=
  ∑ d : K, refinementA ψ ε η d*
    refinementA ψ (fun x => ε x*ψ x) (fun x => ηi x*ν x) d*
    refinementIntensity ψ ε η ηi d*(refinementIntensity ψ ε η ηi d-5)

/-- The nontrivial Mellin-frequency distribution is precisely
G_eta^2 D_eta. The only input concerning the extension is the
degree-five Euler trace identity, separately derived by factorization. -/
theorem normTraceWeighted_nontrivial (ψ ε η ηi ν : K → ℂ)
    (T N E : Z → K)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (hηsum : (∑ x : K, η x)=0) (hηisum : (∑ x : K, ηi x)=0)
    (hν0 : ν 0=0) (hνsum : (∑ x : K, ν x)=0)
    (htrace : ∀ d, coefficientTrace ψ ε η T N E d=
      eulerPower 5 (refinementA ψ ε η d) (refinementB ψ ε η d)) :
    normTraceWeighted ψ ν η T N E=(gaussSumK η ψ)^2*
      offDiagonalMoment ψ ε η ηi ν := by
  have he := coefficientTrace_pair ψ ε η ηi ν T N E hε hη hzero hadd hsquare hn
  simp_rw [htrace] at he
  rw [refinement_fifth_off_diagonal ψ ε η ηi ν hε hη hzero hadd hsquare hn
    hηsum hηisum hν0 hνsum] at he
  change ((Fintype.card K : ℂ)*ε 1*(gaussSumK η ψ)^2)*
      offDiagonalMoment ψ ε η ηi ν=
    (Fintype.card K : ℂ)*ε 1*normTraceWeighted ψ ν η T N E at he
  have hc : (Fintype.card K : ℂ)≠0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
  have heps : ε 1≠0 := by
    intro hz
    have hh := refinement_inverse ψ ε hε hzero hadd hsquare 1
    rw [hz,zero_mul] at hh
    norm_num at hh
  apply mul_left_cancel₀ (mul_ne_zero hc heps)
  linear_combination -he

/-- Separate exactly the trivial Mellin mode from the genuine
nontrivial row statistics. This is the denominator-free version
of (7) of section 81, retaining U_nu(1) until evaluated. -/
theorem normTraceWeighted_distribution {I : Type*} [Fintype I]
    (ψ ε ν J : K → ℂ) (T N E : Z → K)
    (η ηi : I → K → ℂ) (e : I)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ r, IsInverseCharacterPair (η r) (ηi r))
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1)
    (horth : ∀ a b : K, a≠0 → b≠0 →
      (∑ r : I, η r a*ηi r b)=if a=b then (Fintype.card K : ℂ)-1 else 0)
    (htriv : ∀ x : K, x≠0 → η e x=1)
    (htrivi : ∀ x : K, x≠0 → ηi e x=1)
    (hsum : ∀ r, r≠e → (∑ x : K, η r x)=0)
    (hsumi : ∀ r, r≠e → (∑ x : K, ηi r x)=0)
    (hν0 : ν 0=0) (hνsum : (∑ x : K, ν x)=0)
    (htrace : ∀ r d, coefficientTrace ψ ε (η r) T N E d=
      eulerPower 5 (refinementA ψ ε (η r) d) (refinementB ψ ε (η r) d)) :
    ((Fintype.card K : ℂ)-1)*normTraceWeighted ψ ν J T N E=
      (∑ k ∈ Finset.univ.filter (fun k : K => k≠0), J k)*
        normTraceWeighted ψ ν (fun _ => 1) T N E+
      ∑ r ∈ (Finset.univ : Finset I).erase e,
        mellinTransform (ηi r) J*(gaussSumK (η r) ψ)^2*
          offDiagonalMoment ψ ε (η r) (ηi r) ν := by
  classical
  let f : I → ℂ := fun r => mellinTransform (ηi r) J*
    normTraceWeighted ψ ν (η r) T N E
  have hh := normTraceWeighted_mellin ψ ν J T N E η ηi horth
  change (∑ r : I, f r)=_ at hh
  rw [← hh]
  have hpart := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ e)
  rw [← hpart,add_comm]
  have he : normTraceWeighted ψ ν (η e) T N E=
      normTraceWeighted ψ ν (fun _ => 1) T N E := by
    unfold normTraceWeighted
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : N z≠0 ∧ 1+T z≠0
    · rw [if_pos hz,if_pos hz,htriv _ (div_ne_zero hz.1 hz.2)]
    · simp [hz]
  have hm : mellinTransform (ηi e) J=
      ∑ k ∈ Finset.univ.filter (fun k : K => k≠0), J k := by
    unfold mellinTransform
    apply Finset.sum_congr rfl
    intro k hk
    rw [htrivi k (Finset.mem_filter.mp hk).2,one_mul]
  have hf : f e=(∑ k ∈ Finset.univ.filter (fun k : K => k≠0), J k)*
        normTraceWeighted ψ ν (fun _ => 1) T N E := by
    unfold f
    rw [he,hm]
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 := (Finset.mem_erase.mp hr).1
  unfold f
  rw [normTraceWeighted_nontrivial ψ ε (η r) (ηi r) ν T N E hε (hη r)
    hzero hadd hsquare hn (hsum r hr0) (hsumi r hr0) hν0 hνsum (htrace r)]
  ring

end Distribution
end ApnRigidity
