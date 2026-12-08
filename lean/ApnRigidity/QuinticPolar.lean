import ApnRigidity.QuinticDegree
import ApnRigidity.QuinticMasks

open scoped BigOperators Classical

namespace ApnRigidity

section QuinticPolar
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

private theorem two_zero_qp : (2 : L)=0 := by
  simpa using CharP.cast_eq_zero L 2

def quinticE3 (s : ℕ) (x : L) : L :=
  x*x^s*x^(s^2)+x*x^s*x^(s^3)+x*x^s*x^(s^4)+
  x*x^(s^2)*x^(s^3)+x*x^(s^2)*x^(s^4)+x*x^(s^3)*x^(s^4)+
  x^s*x^(s^2)*x^(s^3)+x^s*x^(s^2)*x^(s^4)+
  x^s*x^(s^3)*x^(s^4)+x^(s^2)*x^(s^3)*x^(s^4)

theorem quinticT_square (s : ℕ) (x : L) :
    quinticT s (x^2)=(quinticT s x)^2 := by
  have hp : ∀ n : ℕ, (x^2)^n=(x^n)^2 := by
    intro n
    rw [← pow_mul,← pow_mul,Nat.mul_comm 2 n]
  unfold quinticT
  simp only [hp,square_add_charTwo]

/-- Newton's cubic identity, in a form that avoids division by
small integers and is valid directly in characteristic two. -/
theorem quintic_newton_three (s : ℕ) (x : L) :
    quinticT s (x^3)+quinticT s x*quinticE2 s x+quinticE3 s x=
      quinticT s x*quinticT s (x^2) := by
  have hp : ∀ n k : ℕ, (x^k)^n=(x^n)^k := by
    intro n k
    rw [← pow_mul,← pow_mul,Nat.mul_comm k n]
  have h₂ : (2 : L)=0 := two_zero_qp
  unfold quinticT quinticE2
  simp only [hp s 3,hp (s^2) 3,hp (s^3) 3,hp (s^4) 3,
    hp s 2,hp (s^2) 2,hp (s^3) 2,hp (s^4) 2]
  have hE := show quinticE3 s x =
      x*x^s*x^(s^2)+x*x^s*x^(s^3)+x*x^s*x^(s^4)+
      x*x^(s^2)*x^(s^3)+x*x^(s^2)*x^(s^4)+x*x^(s^3)*x^(s^4)+
      x^s*x^(s^2)*x^(s^3)+x^s*x^(s^2)*x^(s^4)+
      x^s*x^(s^3)*x^(s^4)+x^(s^2)*x^(s^3)*x^(s^4) from rfl
  rw [hE]
  linear_combination 2*(x*x^s*x^(s^2)+x*x^s*x^(s^3)+x*x^s*x^(s^4)+
      x*x^(s^2)*x^(s^3)+x*x^(s^2)*x^(s^4)+x*x^(s^3)*x^(s^4)+
      x^s*x^(s^2)*x^(s^3)+x^s*x^(s^2)*x^(s^4)+
      x^s*x^(s^3)*x^(s^4)+x^(s^2)*x^(s^3)*x^(s^4))*h₂

theorem quinticE3_trace_zero (s : ℕ) (x : L) (hx : quinticT s x=0) :
    quinticE3 s x=quinticT s (x^3) := by
  have h := quintic_newton_three s x
  rw [hx,zero_mul,add_zero,zero_mul] at h
  have h₂ : (2 : L)=0 := two_zero_qp
  linear_combination h-quinticT s (x^3)*h₂

/-- The polar form of the second elementary symmetric function. -/
theorem quinticE2_polar (j : ℕ) (x y : L) :
    quinticE2 (4^j) (x+y)=quinticE2 (4^j) x+quinticE2 (4^j) y+
      quinticT (4^j) x*quinticT (4^j) y+quinticT (4^j) (x*y) := by
  have h₂ : (2 : L)=0 := two_zero_qp
  unfold quinticE2 quinticT
  simp only [fourPower_add,quintic_conjugate_add,mul_pow]
  linear_combination -(x*y+x^(4^j)*y^(4^j)+x^((4^j)^2)*y^((4^j)^2)+
    x^((4^j)^3)*y^((4^j)^3)+x^((4^j)^4)*y^((4^j)^4))*h₂

noncomputable def quinticRadical (s : ℕ) (A B v : L) : L :=
  A*v^2+fieldSquareRoot (A*v)+B*v

theorem quinticRadical_trace_zero (j : ℕ) (A B v : L)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B) (hv : quinticT (4^j) v=0) :
    quinticT (4^j) (quinticRadical (4^j) A B v)=0 := by
  have hr : quinticT (4^j) (fieldSquareRoot (A*v))=0 := by
    have h := quinticT_square (4^j) (fieldSquareRoot (A*v))
    rw [fieldSquareRoot_sq,quinticT_scale _ A v hA,hv,mul_zero] at h
    by_contra hn
    exact (pow_ne_zero 2 hn) h.symm
  unfold quinticRadical
  rw [quinticT_add,quinticT_add,quinticT_scale _ A _ hA,
    quinticT_scale _ B _ hB,quinticT_square,hv,hr]
  simp

/-- The radical has no nonzero trace-zero element for any nonzero
parameter pair. Squaring the radical equation gives a monic cubic
over the fixed field when A is nonzero. -/
theorem quinticRadical_ne_zero (j : ℕ) (A B v : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hv : v ≠ 0) (ht : quinticT (4^j) v=0) :
    quinticRadical (4^j) A B v ≠ 0 := by
  intro he
  by_cases ha : A=0
  · have hb : B ≠ 0 := hAB.resolve_left (fun hn => hn ha)
    have hr : fieldSquareRoot (0 : L)=0 := by
      apply eq_of_square_eq_charTwo
      rw [fieldSquareRoot_sq,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    simp [quinticRadical,ha,hr,mul_ne_zero hb hv] at he
  · have hs := congrArg (fun z : L => z^2) he
    change (A*v^2+fieldSquareRoot (A*v)+B*v)^2=0^2 at hs
    simp only [square_add_charTwo,mul_pow,fieldSquareRoot_sq,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    have hpoly : v^3+(B/A)^2*v+1/A=0 := by
      apply (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hv))
      calc
        _ = A^2*v^4+B^2*v^2+A*v := by field_simp [ha] <;> ring
        _ = 0 := by linear_combination hs
        _ = _ := by ring
    exact quintic_trace_zero_not_cubic j v ((B/A)^2) (1/A) hcard hv ht
      (by rw [← pow_mul,Nat.mul_comm 2 (4^j),pow_mul,div_pow,hB,hA])
      (by rw [div_pow,one_pow,hA]) hpoly

/-- Frobenius-invariant additive characters satisfy the absolute
trace identity for the five-term relative trace. -/
theorem additive_quintic_trace (ψ : L → ℂ) (j : ℕ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (x : L) :
    ψ (quinticT (4^j) x)=ψ x := by
  have hp : ∀ n : ℕ, ψ (x^(2^n))=ψ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,hsquare,ih]
  have hf : ∀ n : ℕ, ψ (x^((4^j)^n))=ψ x := by
    intro n
    have he : (4 : ℕ)^(j*n)=2^(2*(j*n)) := by
      rw [pow_mul (2 : ℕ) 2 (j*n)] <;> norm_num
    rw [← pow_mul,he]
    exact hp _
  have h1 : ψ (x^(4^j))=ψ x := by simpa using hf 1
  unfold quinticT
  rw [hadd,hadd,hadd,hadd,h1,hf 2,hf 3,hf 4]
  rcases binary_character_values ψ hzero hadd x with h | h <;> norm_num [h]

/-- Nondegeneracy of the absolute trace pairing on the relative
trace-zero space. A witness in L is projected to the trace kernel. -/
theorem quintic_trace_pairing_witness (ψ : L → ℂ) (j : ℕ) (c : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (hc : c ≠ 0) (ht : quinticT (4^j) c=0) :
    ∃ y : L, quinticT (4^j) y=0 ∧ ψ (c*y)= -1 := by
  obtain ⟨t,ht'⟩ := hnontrivial
  have hneg := (binary_character_values ψ hzero hadd t).resolve_left ht'
  let a := t/c
  have hfix := quinticT_fixed j a hcard
  refine ⟨a+quinticT (4^j) a,?_ ,?_⟩
  · rw [quinticT_add,quinticT_fixed_scalar _ _ hfix,add_self_charTwo]
  · have hpair : ψ (c*quinticT (4^j) a)=1 := by
      rw [← additive_quintic_trace ψ j hzero hadd hsquare (c*quinticT (4^j) a),
        mul_comm c,quinticT_scale _ _ _ hfix,ht,mul_zero,hzero]
    have ha : c*a=t := by dsimp [a]; field_simp [hc]
    rw [mul_add,hadd,ha,hneg,hpair,mul_one]

/-- The quadratic phase used in §80, written using its absolute
additive character and Newton's cubic identity on the trace kernel. -/
noncomputable def quinticQuadratic (ψ : L → ℂ) (s : ℕ) (A B v : L) : ℂ :=
  ψ (A*v^3+B*quinticE2 s v)

theorem quinticQuadratic_polar (ψ : L → ℂ) (j : ℕ) (A B v y : L)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x)
    (hB : B^(4^j)=B)
    (hv : quinticT (4^j) v=0) (hy : quinticT (4^j) y=0) :
    quinticQuadratic ψ (4^j) A B (v+y)=
      quinticQuadratic ψ (4^j) A B v*quinticQuadratic ψ (4^j) A B y*
      ψ (quinticRadical (4^j) A B v*y) := by
  have h₂ : (2 : L)=0 := two_zero_qp
  have hc : (v+y)^3=v^3+y^3+v^2*y+v*y^2 := by
    linear_combination (v^2*y+v*y^2)*h₂
  have he : quinticE2 (4^j) (v+y)=quinticE2 (4^j) v+
      quinticE2 (4^j) y+quinticT (4^j) (v*y) := by
    rw [quinticE2_polar,hv,hy,zero_mul,add_zero]
  have hr : ψ (A*v*y^2)=ψ (fieldSquareRoot (A*v)*y) := by
    rw [← hsquare (fieldSquareRoot (A*v)*y),mul_pow,fieldSquareRoot_sq]
  have htrace : ψ (B*quinticT (4^j) (v*y))=ψ (B*(v*y)) := by
    rw [← quinticT_scale _ B _ hB,additive_quintic_trace ψ j hzero hadd hsquare]
  unfold quinticQuadratic
  rw [hc,he]
  have hphase :
      A*(v^3+y^3+v^2*y+v*y^2)+B*(quinticE2 (4^j) v+
        quinticE2 (4^j) y+quinticT (4^j) (v*y))=
      (A*v^3+B*quinticE2 (4^j) v)+(A*y^3+B*quinticE2 (4^j) y)+
      (A*v^2*y+A*v*y^2+B*quinticT (4^j) (v*y)) := by ring
  rw [hphase,hadd,hadd,hadd (A*v^2*y+A*v*y^2) _,hadd (A*v^2*y) (A*v*y^2),hr,htrace]
  unfold quinticRadical
  rw [show (A*v^2+fieldSquareRoot (A*v)+B*v)*y=
    A*v^2*y+fieldSquareRoot (A*v)*y+B*(v*y) by ring,
    hadd (A*v^2*y+fieldSquareRoot (A*v)*y) (B*(v*y)),
    hadd (A*v^2*y) (fieldSquareRoot (A*v)*y)]
  <;> ring

end QuinticPolar
end ApnRigidity
