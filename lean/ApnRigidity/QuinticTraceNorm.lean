import ApnRigidity.PowerFibres
import ApnRigidity.CompleteTransfer

open scoped BigOperators Classical

namespace ApnRigidity

section QuinticTraceNorm
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

private theorem two_zero_qtn : (2 : L)=0 := by
  simpa using CharP.cast_eq_zero L 2

/-- The actual sum of the five Frobenius conjugates. -/
def quinticT (s : ℕ) (x : L) : L :=
  x+x^s+x^(s^2)+x^(s^3)+x^(s^4)

/-- The actual product of the five Frobenius conjugates. -/
def quinticN (s : ℕ) (x : L) : L :=
  x*x^s*x^(s^2)*x^(s^3)*x^(s^4)

/-- The second elementary symmetric function of the conjugates. -/
def quinticE2 (s : ℕ) (x : L) : L :=
  x*x^s+x*x^(s^2)+x*x^(s^3)+x*x^(s^4)+
  x^s*x^(s^2)+x^s*x^(s^3)+x^s*x^(s^4)+
  x^(s^2)*x^(s^3)+x^(s^2)*x^(s^4)+x^(s^3)*x^(s^4)

theorem charTwo_pow_twoPower_add (n : ℕ) (x y : L) :
    (x+y)^(2^n)=x^(2^n)+y^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℕ)^(n+1)=2^n*2 by rw [pow_succ]]
    calc
      _ = ((x+y)^(2^n))^2 := pow_mul _ _ _
      _ = (x^(2^n))^2+(y^(2^n))^2 := by rw [ih,square_add_charTwo]
      _ = _ := by rw [pow_mul x,pow_mul y]

theorem fourPower_add (j : ℕ) (x y : L) :
    (x+y)^(4^j)=x^(4^j)+y^(4^j) := by
  have he : (4 : ℕ)^j=2^(2*j) := by rw [pow_mul] <;> norm_num
  rw [he,charTwo_pow_twoPower_add]

theorem quintic_conjugate_add (j i : ℕ) (x y : L) :
    (x+y)^((4^j)^i)=x^((4^j)^i)+y^((4^j)^i) := by
  rw [← pow_mul]
  exact fourPower_add (j*i) x y

theorem fixed_pow_iterate (s i : ℕ) (x : L) (hx : x^s=x) :
    x^(s^i)=x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_mul,ih,hx]

theorem quinticT_add (j : ℕ) (x y : L) :
    quinticT (4^j) (x+y)=quinticT (4^j) x+quinticT (4^j) y := by
  unfold quinticT
  rw [fourPower_add j x y,quintic_conjugate_add j 2 x y,
    quintic_conjugate_add j 3 x y,quintic_conjugate_add j 4 x y]
  ring

theorem quinticT_fixed_scalar (s : ℕ) (x : L) (hx : x^s=x) :
    quinticT s x=x := by
  unfold quinticT
  rw [hx,fixed_pow_iterate s 2 x hx,fixed_pow_iterate s 3 x hx,
    fixed_pow_iterate s 4 x hx]
  linear_combination 2*x*two_zero_qtn (L:=L)

theorem quinticT_scale (s : ℕ) (t x : L) (ht : t^s=t) :
    quinticT s (t*x)=t*quinticT s x := by
  unfold quinticT
  simp only [mul_pow,ht,fixed_pow_iterate s 2 t ht,
    fixed_pow_iterate s 3 t ht,fixed_pow_iterate s 4 t ht]
  ring

theorem quinticN_mul (s : ℕ) (x y : L) :
    quinticN s (x*y)=quinticN s x*quinticN s y := by
  unfold quinticN
  simp only [mul_pow]
  ring

theorem quinticN_fixed_scalar (s : ℕ) (x : L) (hx : x^s=x) :
    quinticN s x=x^5 := by
  unfold quinticN
  rw [hx,fixed_pow_iterate s 2 x hx,fixed_pow_iterate s 3 x hx,
    fixed_pow_iterate s 4 x hx]
  ring

theorem quinticN_scale (s : ℕ) (t x : L) (ht : t^s=t) :
    quinticN s (t*x)=t^5*quinticN s x := by
  rw [quinticN_mul,quinticN_fixed_scalar s t ht]

theorem quinticN_ne_zero (s : ℕ) (x : L) (hx : x ≠ 0) :
    quinticN s x ≠ 0 := by
  unfold quinticN
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx
    (pow_ne_zero _ hx)) (pow_ne_zero _ hx)) (pow_ne_zero _ hx)) (pow_ne_zero _ hx)

theorem quinticT_zero (j : ℕ) : quinticT (4^j) (0 : L)=0 := by
  have hs : (4 : ℕ)^j ≠ 0 := pow_ne_zero _ (by decide)
  unfold quinticT
  simp [zero_pow hs,zero_pow (pow_ne_zero 2 hs),
    zero_pow (pow_ne_zero 3 hs),zero_pow (pow_ne_zero 4 hs)]

theorem quinticN_zero (s : ℕ) : quinticN s (0 : L)=0 := by
  unfold quinticN
  simp

theorem quinticE2_scale (s : ℕ) (t x : L) (ht : t^s=t) :
    quinticE2 s (t*x)=t^2*quinticE2 s x := by
  unfold quinticE2
  simp only [mul_pow,ht,fixed_pow_iterate s 2 t ht,
    fixed_pow_iterate s 3 t ht,fixed_pow_iterate s 4 t ht]
  ring

/-- In characteristic two, the degree-five second symmetric
coefficient is unchanged by translation by a fixed scalar. -/
theorem quinticE2_translate (j : ℕ) (x t : L) (ht : t^(4^j)=t) :
    quinticE2 (4^j) (x+t)=quinticE2 (4^j) x := by
  unfold quinticE2
  rw [fourPower_add j x t,quintic_conjugate_add j 2 x t,
    quintic_conjugate_add j 3 x t,quintic_conjugate_add j 4 x t,
    ht,fixed_pow_iterate (4^j) 2 t ht,fixed_pow_iterate (4^j) 3 t ht,
    fixed_pow_iterate (4^j) 4 t ht]
  have h₂ : (2 : L)=0 := two_zero_qtn
  linear_combination (2*t*(x+x^(4^j)+x^((4^j)^2)+x^((4^j)^3)+x^((4^j)^4))+5*t^2)*h₂

/-- The Frobenius conjugates cycle exactly, using the actual finite-field
cardinality rather than an assumed trace identity. -/
theorem quinticT_fixed (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) :
    (quinticT (4^j) x)^(4^j)=quinticT (4^j) x := by
  have h : x^((4^j)^5)=x := by rw [← hcard]; exact FiniteField.pow_card x
  unfold quinticT
  have h₁ : (x^(4^j))^(4^j)=x^((4^j)^2) := by rw [← pow_mul,pow_two]
  have hstep : ∀ i : ℕ, (x^((4^j)^i))^(4^j)=x^((4^j)^(i+1)) := by
    intro i
    rw [← pow_mul,pow_succ]
  simp only [fourPower_add,h₁,hstep,h]
  ring

theorem quinticN_fixed (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) :
    (quinticN (4^j) x)^(4^j)=quinticN (4^j) x := by
  have h : x^((4^j)^5)=x := by rw [← hcard]; exact FiniteField.pow_card x
  unfold quinticN
  have h₁ : (x^(4^j))^(4^j)=x^((4^j)^2) := by rw [← pow_mul,pow_two]
  have hstep : ∀ i : ℕ, (x^((4^j)^i))^(4^j)=x^((4^j)^(i+1)) := by
    intro i
    rw [← pow_mul,pow_succ]
  simp only [mul_pow,h₁,hstep,h]
  ring

theorem quinticE2_fixed (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) :
    (quinticE2 (4^j) x)^(4^j)=quinticE2 (4^j) x := by
  have h : x^((4^j)^5)=x := by rw [← hcard]; exact FiniteField.pow_card x
  unfold quinticE2
  have h₁ : (x^(4^j))^(4^j)=x^((4^j)^2) := by rw [← pow_mul,pow_two]
  have hstep : ∀ i : ℕ, (x^((4^j)^i))^(4^j)=x^((4^j)^(i+1)) := by
    intro i
    rw [← pow_mul,pow_succ]
  simp only [fourPower_add,mul_pow,h₁,hstep,h]
  ring

end QuinticTraceNorm
end ApnRigidity
