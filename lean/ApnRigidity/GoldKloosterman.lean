import ApnRigidity.CharacterFilter

open scoped BigOperators Classical

namespace ApnRigidity

section GoldKloosterman
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_gk : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

/-- Additive orthogonality at every nonzero scalar, by translation. -/
theorem additive_sum_zero_scaled (ψ : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) (c : K) (hc : c ≠ 0) :
    (∑ x : K, ψ (c*x))=0 := by
  classical
  obtain ⟨t,ht⟩ := hnontrivial
  let e : K ≃ K :=
    { toFun := fun x => x+t/c
      invFun := fun x => x-t/c
      left_inv := fun x => add_sub_cancel_right x (t/c)
      right_inv := fun x => sub_add_cancel x (t/c) }
  have hs := Equiv.sum_comp e (fun x : K => ψ (c*x))
  change (∑ x : K, ψ (c*(x+t/c)))=∑ x : K, ψ (c*x) at hs
  have he : (∑ x : K, ψ (c*(x+t/c)))=
      ∑ x : K, ψ t*ψ (c*x) := by
    apply Finset.sum_congr rfl
    intro x _
    have hp : c*(x+t/c)=t+c*x := by field_simp [hc] <;> ring
    rw [hp,hadd]
  rw [he,← Finset.mul_sum] at hs
  have hz : (ψ t-1)*(∑ x : K, ψ (c*x))=0 := by
    linear_combination hs
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

/-- Every nonzero resolvent coordinate y determines exactly one
parameter r. The zero-coordinate contribution is absent. -/
theorem weighted_resolvent_reindex (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (q c : K) (hq : q ≠ 0) :
    (∑ r : K, ψ (c*r)*(∑ y ∈ quadraticRoots r (q^3), χ y))=
      ∑ y : K, χ y*ψ (c*(y+q^3/y)) := by
  classical
  have he :
      (∑ r : K, ψ (c*r)*(∑ y ∈ quadraticRoots r (q^3), χ y))=
      ∑ r : K, ∑ y : K, if y^2+r*y=q^3 then ψ (c*r)*χ y else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    unfold quadraticRoots
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y^2+r*y=q^3 <;> simp [h]
  rw [he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y=0
  · subst y
    simp [hχ0]
  · have hcalc : (y+q^3/y)*y=y^2+q^3 := by
      field_simp [hy] <;> ring
    have hh : ∀ r : K, y^2+r*y=q^3 ↔ r=y+q^3/y := by
      intro r
      constructor
      · intro hr
        apply mul_right_cancel₀ hy
        rw [hcalc]
        linear_combination hr-y^2*two_zero_gk (K:=K)
      · intro hr
        rw [hr,hcalc]
        linear_combination y^2*two_zero_gk (K:=K)
    simp_rw [hh]
    simpa [mul_comm]

/-- Gold sum reindexed by the certified cubic-character root filter.
This avoids any quadratic extension or norm-torus argument. -/
theorem gold_resolvent_sum (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω q c : K) (hω : ω^2+ω+1=0) (hq : q ≠ 0) (hc : c ≠ 0) :
    (∑ x : K, ψ (c*(x^3+q*x)))=
      ∑ y : K, χ y*ψ (c*(y+q^3/y)) := by
  classical
  have he : (∑ x : K, ψ (c*(x^3+q*x)))=
      ∑ r : K, ψ (c*r)*((cubicRoots q r).card : ℂ) := by
    calc
      _ = ∑ r : K, ∑ _x ∈ Finset.univ.filter (fun x : K => x^3+q*x=r), ψ (c*r) :=
        (Finset.sum_fiberwise' Finset.univ (fun x : K => x^3+q*x)
          (fun r : K => ψ (c*r))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        change (∑ _x ∈ cubicRoots q r, ψ (c*r))=_
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hcount : ∀ r : K, ((cubicRoots q r).card : ℂ)=
      1+∑ y ∈ quadraticRoots r (q^3), χ y := by
    intro r
    have hf := cubic_character_filter χ hχ0 hmul hcube hχnontrivial ω q r hω hq
    linear_combination -hf
  rw [he]
  simp_rw [hcount,mul_add,mul_one]
  rw [Finset.sum_add_distrib,additive_sum_zero_scaled ψ hadd hψnontrivial c hc,zero_add]
  simpa only [mul_add] using weighted_resolvent_reindex χ ψ hχ0 q c hq

/-- A nonzero scalar times reciprocal is an involution, including zero
with the field's zero-division convention. -/
theorem reciprocal_involution (a x : K) (ha : a ≠ 0) : a/(a/x)=x := by
  by_cases hx : x=0
  · simp [hx]
  · field_simp [hx,ha] <;> ring

def reciprocalEquiv (a : K) (ha : a ≠ 0) : K ≃ K :=
  { toFun := fun x => a/x
    invFun := fun x => a/x
    left_inv := fun x => reciprocal_involution a x ha
    right_inv := fun x => reciprocal_involution a x ha }

/-- The normalized twisted Kloosterman identity follows by inversion
of the resolvent coordinate, using only cubic character laws. -/
theorem gold_twisted_normalized (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω q c : K) (hω : ω^2+ω+1=0) (hq : q ≠ 0) (hc : c ≠ 0) :
    (∑ x : K, ψ (c*(x^3+q*x)))=
      χ c*(∑ z : K, (χ z)^2*ψ (z+c^2*q^3/z)) := by
  classical
  rw [gold_resolvent_sum χ ψ hχ0 hmul hcube hχnontrivial hadd hψnontrivial
    ω q c hω hq hc,Finset.mul_sum]
  let a := c*q^3
  have ha : a ≠ 0 := mul_ne_zero hc (pow_ne_zero 3 hq)
  calc
    _ = ∑ z : K, χ (a/z)*ψ (c*(a/z+q^3/(a/z))) :=
      (Equiv.sum_comp (reciprocalEquiv a ha)
        (fun y : K => χ y*ψ (c*(y+q^3/y)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z=0
      · simp [hz,hχ0]
      · have hp : a/z*z=a := by field_simp [hz]
        have hprod : χ (a/z)*χ z=χ c := by
          rw [← hmul,hp]
          change χ (c*q^3)=χ c
          rw [hmul,hcube q hq,mul_one]
        have hcz := character_value_cube χ hmul hcube z hz
        have hratio : χ (a/z)=χ c*(χ z)^2 := by
          linear_combination (χ z)^2*hprod-χ (a/z)*hcz
        have hphase : c*(a/z+q^3/(a/z))=z+c^2*q^3/z := by
          dsimp [a]
          field_simp [hc,hq,hz] <;> ring
        rw [hratio,hphase]
        ring

noncomputable def goldW (ψ : K → ℂ) (c d : K) : ℂ :=
  ∑ x : K, ψ (c*x^3+d*x)

noncomputable def twistedKl (χ ψ : K → ℂ) (h : K) : ℂ :=
  ∑ z : K, (χ z)^2*ψ (z+h/z)

/-- The exact identity (12) in §84.5 for c,d nonzero. The Kloosterman
sum is written with the zero-extended cubic character, so z=0 has weight
zero. No norm-torus result or Gauss-sum evaluation is a hypothesis. -/
theorem gold_twisted_kloosterman (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω c d : K) (hω : ω^2+ω+1=0) (hc : c ≠ 0) (hd : d ≠ 0) :
    goldW ψ c d=χ c*twistedKl χ ψ (d^3/c) := by
  let q := d/c
  have hq : q ≠ 0 := div_ne_zero hd hc
  have he : ∀ x : K, c*x^3+d*x=c*(x^3+q*x) := by
    intro x
    dsimp [q]
    field_simp [hc] <;> ring
  have hh : c^2*q^3=d^3/c := by
    dsimp [q]
    field_simp [hc] <;> ring
  unfold goldW twistedKl
  simp_rw [he]
  rw [gold_twisted_normalized χ ψ hχ0 hmul hcube hχnontrivial hadd hψnontrivial
    ω q c hω hq hc,hh]

end GoldKloosterman
end ApnRigidity
