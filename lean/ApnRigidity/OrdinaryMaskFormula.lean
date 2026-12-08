import ApnRigidity.QuinticMasks

open scoped BigOperators Classical

namespace ApnRigidity

section OrdinaryMaskFormula
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

def ordinaryMaskZ (s : ℕ) (a : L) : L :=
  quinticMaskZ s (quinticMaskY s a)

def ordinaryMaskU (s : ℕ) (a : L) : L :=
  1+quinticT s (ordinaryMaskZ s a)

theorem quinticN_div (s : ℕ) (a b : L) :
    quinticN s (a/b)=quinticN s a/quinticN s b := by
  unfold quinticN
  simp only [div_pow]
  by_cases hb : b=0
  · subst b
    simp
  · field_simp [hb,pow_ne_zero _ hb] <;> ring

/-- The parameter u is exactly the original norm divided by trace cubed. -/
theorem ordinaryMaskU_formula (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    ordinaryMaskU (4^j) a=quinticN (4^j) a/(quinticT (4^j) a)^3 := by
  have ha0 : a ≠ 0 := by
    intro he
    exact ha (by rw [he,quinticT_zero])
  have hn := quinticN_ne_zero (4^j) a ha0
  unfold ordinaryMaskU ordinaryMaskZ
  rw [quinticMaskZ_trace j _ hcard (quinticMaskY_trace_ne_zero j a hcard ha),
    ← add_assoc,add_self_charTwo,zero_add,quinticMaskY_trace j a hcard]
  field_simp [ha,hn] <;> ring

theorem ordinaryMaskU_ne_zero (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    ordinaryMaskU (4^j) a ≠ 0 := by
  have ha0 : a ≠ 0 := by
    intro he
    exact ha (by rw [he,quinticT_zero])
  rw [ordinaryMaskU_formula j a hcard ha]
  exact div_ne_zero (quinticN_ne_zero _ a ha0) (pow_ne_zero _ ha)

theorem ordinaryMaskU_fixed (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    (ordinaryMaskU (4^j) a)^(4^j)=ordinaryMaskU (4^j) a := by
  rw [ordinaryMaskU_formula j a hcard ha]
  exact fixed_div_power _ _ _ (quinticN_fixed j a hcard)
    (fixed_nat_power _ _ _ (quinticT_fixed j a hcard))

theorem ordinaryMaskZ_formula (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    ordinaryMaskZ (4^j) a=a/quinticT (4^j) a+ordinaryMaskU (4^j) a := by
  have ha0 : a ≠ 0 := by
    intro he
    exact ha (by rw [he,quinticT_zero])
  have hn := quinticN_ne_zero (4^j) a ha0
  rw [ordinaryMaskU_formula j a hcard ha]
  unfold ordinaryMaskZ quinticMaskZ
  rw [quinticMaskY_trace j a hcard]
  unfold quinticMaskY
  field_simp [ha,hn] <;> ring

/-- The norm-lifted cubic-character weight is preserved by the
ordinary mask map. The trace factor is a nonzero cube. -/
theorem ordinaryMask_character (χ : L → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (j : ℕ) (a : L) (hcard : Fintype.card L=(4^j)^5)
    (ha : quinticT (4^j) a ≠ 0) :
    χ (quinticN (4^j) a)=χ (ordinaryMaskU (4^j) a) := by
  have he : quinticN (4^j) a=ordinaryMaskU (4^j) a*(quinticT (4^j) a)^3 := by
    rw [ordinaryMaskU_formula j a hcard ha]
    field_simp [ha]
  rw [he,hmul,hcube _ ha,mul_one]

/-- The second symmetric coefficient of z is the original e2(a)
divided by the trace squared. -/
theorem ordinaryMask_e2 (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    quinticE2 (4^j) (ordinaryMaskZ (4^j) a)=
      quinticE2 (4^j) a/(quinticT (4^j) a)^2 := by
  rw [ordinaryMaskZ_formula j a hcard ha,
    quinticE2_translate j _ _ (ordinaryMaskU_fixed j a hcard ha)]
  rw [show a/quinticT (4^j) a=(1/quinticT (4^j) a)*a by ring,
    quinticE2_scale]
  · field_simp [ha] <;> ring
  · exact fixed_div_power _ _ _ (one_pow _) (quinticT_fixed j a hcard)

theorem ordinaryMask_phase (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    quinticE2 (4^j) a/(quinticT (4^j) a)^2+
      quinticN (4^j) a/(quinticT (4^j) a)^3=
      quinticE2 (4^j) (ordinaryMaskZ (4^j) a)+ordinaryMaskU (4^j) a := by
  rw [ordinaryMask_e2 j a hcard ha,ordinaryMaskU_formula j a hcard ha]

/-- The Kloosterman parameter in the external ordinary Walsh formula
simplifies exactly to N(z)/u. This is purely field algebra. -/
theorem ordinaryMask_kl_parameter (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    quinticN (4^j) ((quinticT (4^j) a)^2+quinticN (4^j) a/a)/
      (quinticT (4^j) a)^12 =
      quinticN (4^j) (ordinaryMaskZ (4^j) a)/ordinaryMaskU (4^j) a := by
  have ha0 : a ≠ 0 := by
    intro he
    exact ha (by rw [he,quinticT_zero])
  have hn := quinticN_ne_zero (4^j) a ha0
  let A := quinticT (4^j) a
  let B := quinticN (4^j) a
  let z := ordinaryMaskZ (4^j) a
  have hA : A ≠ 0 := ha
  have hB : B ≠ 0 := hn
  have hAfix : A^(4^j)=A := quinticT_fixed j a hcard
  have hz : z=a/A+B/A^3 := by
    dsimp [z,A,B]
    rw [ordinaryMaskZ_formula j a hcard ha,ordinaryMaskU_formula j a hcard ha]
  have hfactor : A^2+B/a=(A^3/a)*z := by
    rw [hz]
    field_simp [hA,ha0] <;> ring
  have hnorm : quinticN (4^j) (A^3/a)=A^15/B := by
    rw [quinticN_div,quinticN_fixed_scalar _ _ (fixed_nat_power _ _ _ hAfix)]
    change (A^3)^5/B=A^15/B
    ring
  change quinticN (4^j) (A^2+B/a)/A^12=_
  rw [hfactor,quinticN_mul,hnorm,ordinaryMaskU_formula j a hcard ha]
  change A^15/B*quinticN (4^j) z/A^12=
    quinticN (4^j) z/(B/A^3)
  field_simp [hA,hB] <;> ring

/-- The ordinary formula can now be transported pointwise, with the
external signed Walsh evaluation stated explicitly as a premise. -/
theorem ordinaryMask_transport_formula (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0)
    (ψ Kl : L → ℂ) (W : ℂ)
    (hWalsh :
      W=ψ (quinticE2 (4^j) a/(quinticT (4^j) a)^2+
          quinticN (4^j) a/(quinticT (4^j) a)^3)*
        Kl (quinticN (4^j) ((quinticT (4^j) a)^2+quinticN (4^j) a/a)/
          (quinticT (4^j) a)^12)) :
    W=ψ (quinticE2 (4^j) (ordinaryMaskZ (4^j) a)+ordinaryMaskU (4^j) a)*
      Kl (quinticN (4^j) (ordinaryMaskZ (4^j) a)/ordinaryMaskU (4^j) a) := by
  rw [ordinaryMask_phase j a hcard ha,ordinaryMask_kl_parameter j a hcard ha] at hWalsh
  exact hWalsh

end OrdinaryMaskFormula
end ApnRigidity
