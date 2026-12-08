import ApnRigidity.QuinticTraceNorm
import ApnRigidity.SignedRatio

open scoped BigOperators Classical

namespace ApnRigidity

section QuinticMasks
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

noncomputable def fieldSquareRoot (x : L) : L :=
  (Equiv.ofBijective (fun z : L => z^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩).symm x

theorem fieldSquareRoot_sq (x : L) : (fieldSquareRoot x)^2=x := by
  unfold fieldSquareRoot
  let e : L ≃ L := Equiv.ofBijective (fun z : L => z^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  change e (e.symm x)=x
  exact e.apply_symm_apply x

theorem fieldSquareRoot_ne_zero (x : L) (hx : x ≠ 0) : fieldSquareRoot x ≠ 0 := by
  intro h
  have he := fieldSquareRoot_sq x
  rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact hx he.symm

theorem fieldSquareRoot_fixed (s : ℕ) (x : L) (hx : x^s=x) :
    (fieldSquareRoot x)^s=fieldSquareRoot x := by
  apply eq_of_square_eq_charTwo
  calc
    ((fieldSquareRoot x)^s)^2=((fieldSquareRoot x)^2)^s := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm s 2]
    _=x^s := by rw [fieldSquareRoot_sq]
    _=x := hx
    _=(fieldSquareRoot x)^2 := (fieldSquareRoot_sq x).symm

theorem fixed_div_power (s : ℕ) (a b : L) (ha : a^s=a) (hb : b^s=b) :
    (a/b)^s=a/b := by rw [div_pow,ha,hb]

theorem fixed_nat_power (s n : ℕ) (a : L) (ha : a^s=a) :
    (a^n)^s=a^n := by
  rw [← pow_mul,Nat.mul_comm n s,pow_mul,ha]

/-- First stage a -> y=T(a)^2*a/N(a) of the ordinary mask map. -/
def quinticMaskY (s : ℕ) (a : L) : L :=
  (quinticT s a)^2/quinticN s a*a

noncomputable def quinticMaskYInverse (s : ℕ) (y : L) : L :=
  quinticT s y/fieldSquareRoot (quinticN s y)*y

theorem quinticMaskY_trace (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) :
    quinticT (4^j) (quinticMaskY (4^j) a)=
      (quinticT (4^j) a)^3/quinticN (4^j) a := by
  unfold quinticMaskY
  rw [quinticT_scale]
  · ring
  · exact fixed_div_power _ _ _
      (fixed_nat_power _ _ _ (quinticT_fixed j a hcard))
      (quinticN_fixed j a hcard)

theorem quinticMaskY_norm (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : a ≠ 0) :
    quinticN (4^j) (quinticMaskY (4^j) a)=
      (quinticT (4^j) a)^10/(quinticN (4^j) a)^4 := by
  unfold quinticMaskY
  rw [quinticN_scale]
  · have hn := quinticN_ne_zero (4^j) a ha
    field_simp [hn] <;> ring
  · exact fixed_div_power _ _ _
      (fixed_nat_power _ _ _ (quinticT_fixed j a hcard))
      (quinticN_fixed j a hcard)

theorem quinticMaskY_trace_ne_zero (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    quinticT (4^j) (quinticMaskY (4^j) a) ≠ 0 := by
  have ha0 : a ≠ 0 := by
    intro h
    exact ha (by rw [h,quinticT_zero])
  rw [quinticMaskY_trace j a hcard]
  exact div_ne_zero (pow_ne_zero 3 ha) (quinticN_ne_zero _ a ha0)

theorem quinticMaskY_inverse_trace (j : ℕ) (y : L)
    (hcard : Fintype.card L=(4^j)^5) :
    quinticT (4^j) (quinticMaskYInverse (4^j) y)=
      (quinticT (4^j) y)^2/fieldSquareRoot (quinticN (4^j) y) := by
  unfold quinticMaskYInverse
  rw [quinticT_scale]
  · ring
  · exact fixed_div_power _ _ _ (quinticT_fixed j y hcard)
      (fieldSquareRoot_fixed _ _ (quinticN_fixed j y hcard))

theorem quinticMaskY_inverse_norm (j : ℕ) (y : L)
    (hcard : Fintype.card L=(4^j)^5) (hy : y ≠ 0) :
    quinticN (4^j) (quinticMaskYInverse (4^j) y)=
      (quinticT (4^j) y)^5/(fieldSquareRoot (quinticN (4^j) y))^3 := by
  unfold quinticMaskYInverse
  rw [quinticN_scale]
  · have hc := fieldSquareRoot_ne_zero _ (quinticN_ne_zero (4^j) y hy)
    let c := fieldSquareRoot (quinticN (4^j) y)
    change (quinticT (4^j) y/c)^5*quinticN (4^j) y=(quinticT (4^j) y)^5/c^3
    have he : c^2=quinticN (4^j) y := fieldSquareRoot_sq _
    calc
      _ = (quinticT (4^j) y/c)^5*c^2 := congrArg (fun z : L => (quinticT (4^j) y/c)^5*z) he.symm
      _ = _ := by field_simp [hc,show c ≠ 0 from hc] <;> ring
  · exact fixed_div_power _ _ _ (quinticT_fixed j y hcard)
      (fieldSquareRoot_fixed _ _ (quinticN_fixed j y hcard))

theorem quinticMaskY_inverse_trace_ne_zero (j : ℕ) (y : L)
    (hcard : Fintype.card L=(4^j)^5) (hy : quinticT (4^j) y ≠ 0) :
    quinticT (4^j) (quinticMaskYInverse (4^j) y) ≠ 0 := by
  have hy0 : y ≠ 0 := by
    intro h
    exact hy (by rw [h,quinticT_zero])
  rw [quinticMaskY_inverse_trace j y hcard]
  exact div_ne_zero (pow_ne_zero 2 hy)
    (fieldSquareRoot_ne_zero _ (quinticN_ne_zero (4^j) y hy0))

/-- The inverse on the whole nonzero-trace domain is explicit. -/
theorem quinticMaskY_left (j : ℕ) (a : L)
    (hcard : Fintype.card L=(4^j)^5) (ha : quinticT (4^j) a ≠ 0) :
    quinticMaskYInverse (4^j) (quinticMaskY (4^j) a)=a := by
  have ha0 : a ≠ 0 := by
    intro h
    exact ha (by rw [h,quinticT_zero])
  have hn := quinticN_ne_zero (4^j) a ha0
  have hr : fieldSquareRoot (quinticN (4^j) (quinticMaskY (4^j) a))=
      (quinticT (4^j) a)^5/(quinticN (4^j) a)^2 := by
    apply eq_of_square_eq_charTwo
    rw [fieldSquareRoot_sq,quinticMaskY_norm j a hcard ha0]
    field_simp [hn] <;> ring
  unfold quinticMaskYInverse
  rw [quinticMaskY_trace j a hcard,hr]
  unfold quinticMaskY
  field_simp [ha,hn] <;> ring

theorem quinticMaskY_right (j : ℕ) (y : L)
    (hcard : Fintype.card L=(4^j)^5) (hy : quinticT (4^j) y ≠ 0) :
    quinticMaskY (4^j) (quinticMaskYInverse (4^j) y)=y := by
  have hy0 : y ≠ 0 := by
    intro h
    exact hy (by rw [h,quinticT_zero])
  have hc := fieldSquareRoot_ne_zero _ (quinticN_ne_zero (4^j) y hy0)
  unfold quinticMaskY
  rw [quinticMaskY_inverse_trace j y hcard,quinticMaskY_inverse_norm j y hcard hy0]
  unfold quinticMaskYInverse
  field_simp [hy,hc] <;> ring

/-- Second stage y -> z=(1+y)/T(y), with inverse y=1+z/(1+T(z)). -/
def quinticMaskZ (s : ℕ) (y : L) : L :=
  (1+y)/quinticT s y

def quinticMaskZInverse (s : ℕ) (z : L) : L :=
  1+z/(1+quinticT s z)

theorem quinticT_one (s : ℕ) : quinticT s (1 : L)=1 :=
  quinticT_fixed_scalar s 1 (one_pow _)

theorem quinticN_one (s : ℕ) : quinticN s (1 : L)=1 := by
  unfold quinticN
  simp

theorem quinticMaskZ_trace (j : ℕ) (y : L)
    (hcard : Fintype.card L=(4^j)^5) (hy : quinticT (4^j) y ≠ 0) :
    quinticT (4^j) (quinticMaskZ (4^j) y)=1+1/quinticT (4^j) y := by
  unfold quinticMaskZ
  rw [show (1+y)/quinticT (4^j) y=(1/quinticT (4^j) y)*(1+y) by ring,
    quinticT_scale,quinticT_add,quinticT_one]
  · field_simp [hy] <;> ring
  · exact fixed_div_power _ _ _ (one_pow _) (quinticT_fixed j y hcard)

theorem quinticMaskZ_inverse_trace (j : ℕ) (z : L)
    (hcard : Fintype.card L=(4^j)^5) (hz : quinticT (4^j) z ≠ 1) :
    quinticT (4^j) (quinticMaskZInverse (4^j) z)=1/(1+quinticT (4^j) z) := by
  have hd : 1+quinticT (4^j) z ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hz
  have hfix : (1+quinticT (4^j) z)^(4^j)=1+quinticT (4^j) z := by
    rw [fourPower_add,one_pow,quinticT_fixed j z hcard]
  unfold quinticMaskZInverse
  rw [quinticT_add,quinticT_one,
    show z/(1+quinticT (4^j) z)=(1/(1+quinticT (4^j) z))*z by ring,
    quinticT_scale]
  · field_simp [hd]
    have h₂ : (2 : L)=0 := by simpa using CharP.cast_eq_zero L 2
    linear_combination quinticT (4^j) z*h₂
  · exact fixed_div_power _ _ _ (one_pow _) hfix

theorem quinticMaskZ_left (j : ℕ) (y : L)
    (hcard : Fintype.card L=(4^j)^5) (hy : quinticT (4^j) y ≠ 0) :
    quinticMaskZInverse (4^j) (quinticMaskZ (4^j) y)=y := by
  unfold quinticMaskZInverse
  rw [quinticMaskZ_trace j y hcard hy,← add_assoc,add_self_charTwo,zero_add]
  unfold quinticMaskZ
  have he : ((1+y)/quinticT (4^j) y)/(1/quinticT (4^j) y)=1+y := by
    field_simp [hy] <;> ring
  rw [he,← add_assoc,add_self_charTwo,zero_add]

theorem quinticMaskZ_right (j : ℕ) (z : L)
    (hcard : Fintype.card L=(4^j)^5) (hz : quinticT (4^j) z ≠ 1) :
    quinticMaskZ (4^j) (quinticMaskZInverse (4^j) z)=z := by
  have hd : 1+quinticT (4^j) z ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hz
  unfold quinticMaskZ
  rw [quinticMaskZ_inverse_trace j z hcard hz]
  unfold quinticMaskZInverse
  rw [← add_assoc,add_self_charTwo,zero_add]
  field_simp [hd]

/-- The ordinary-mask coordinates of §80.3 are a genuine equivalence
on the exact two trace domains. -/
noncomputable def ordinaryMaskEquiv (j : ℕ)
    (hcard : Fintype.card L=(4^j)^5) :
    {a : L // quinticT (4^j) a ≠ 0} ≃ {z : L // quinticT (4^j) z ≠ 1} where
  toFun a := ⟨quinticMaskZ (4^j) (quinticMaskY (4^j) (a : L)),by
    rw [quinticMaskZ_trace j _ hcard (quinticMaskY_trace_ne_zero j (a : L) hcard a.property)]
    intro he
    have hz : (1 : L)/quinticT (4^j) (quinticMaskY (4^j) (a : L))=0 := by
      linear_combination he
    exact div_ne_zero one_ne_zero (quinticMaskY_trace_ne_zero j (a : L) hcard a.property) hz⟩
  invFun z := ⟨quinticMaskYInverse (4^j) (quinticMaskZInverse (4^j) (z : L)),by
    apply quinticMaskY_inverse_trace_ne_zero j _ hcard
    rw [quinticMaskZ_inverse_trace j (z : L) hcard z.property]
    exact div_ne_zero one_ne_zero (by
      simpa only [add_comm] using add_one_ne_zero_charTwo z.property)⟩
  left_inv a := by
    apply Subtype.ext
    change quinticMaskYInverse (4^j)
      (quinticMaskZInverse (4^j) (quinticMaskZ (4^j) (quinticMaskY (4^j) (a : L))))=(a : L)
    rw [quinticMaskZ_left j _ hcard (quinticMaskY_trace_ne_zero j (a : L) hcard a.property),
      quinticMaskY_left j (a : L) hcard a.property]
  right_inv z := by
    apply Subtype.ext
    change quinticMaskZ (4^j)
      (quinticMaskY (4^j) (quinticMaskYInverse (4^j) (quinticMaskZInverse (4^j) (z : L))))=(z : L)
    have hy : quinticT (4^j) (quinticMaskZInverse (4^j) (z : L)) ≠ 0 := by
      rw [quinticMaskZ_inverse_trace j (z : L) hcard z.property]
      exact div_ne_zero one_ne_zero (by
        simpa only [add_comm] using add_one_ne_zero_charTwo z.property)
    rw [quinticMaskY_right j _ hcard hy,quinticMaskZ_right j (z : L) hcard z.property]

theorem ordinaryMask_one (j : ℕ) (hcard : Fintype.card L=(4^j)^5) :
    (ordinaryMaskEquiv j hcard ⟨1,by rw [quinticT_one]; exact one_ne_zero⟩).val=0 := by
  change quinticMaskZ (4^j) (quinticMaskY (4^j) (1 : L))=0
  have hy : quinticMaskY (4^j) (1 : L)=1 := by simp [quinticMaskY,quinticT_one,quinticN_one]
  rw [hy]
  simp [quinticMaskZ,add_self_charTwo]

end QuinticMasks
end ApnRigidity
