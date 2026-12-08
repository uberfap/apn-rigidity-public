import ApnRigidity.QuinticGauss
import ApnRigidity.PeriodFive

open scoped BigOperators Classical
open Polynomial

namespace ApnRigidity

section QuinticGaussSign
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- The actual fixed field has the prescribed base cardinality:
the embedded base field supplies all the roots of X^s-X. -/
theorem quinticFixedDomain_card {K : Type*} [Field K] [Fintype K]
    (i : K →+* L) (j : ℕ) (hj : j ≠ 0) (hK : Fintype.card K=4^j) :
    (quinticFixedDomain j : Finset L).card=4^j := by
  classical
  let S : Finset L := quinticFixedDomain j
  let p : L[X] := X^(4^j)-X
  have hs : 1<(4 : ℕ)^j := Nat.one_lt_pow hj (by decide)
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hs
  have hdeg : p.natDegree=4^j := FiniteField.X_pow_card_sub_X_natDegree_eq L hs
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
    have he := (mem_quinticFixedDomain j x).mp hx
    change p.eval x=0
    simp [p,he]
  have hupper : S.card ≤ 4^j := by
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans_eq hdeg))
  have hlower : 4^j ≤ S.card := by
    let I : Finset L := Finset.univ.image i
    have hI : I.card=4^j := by
      unfold I
      rw [Finset.card_image_of_injective _ i.injective]
      simp [hK]
    rw [← hI]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    apply (mem_quinticFixedDomain j _).mpr
    rw [← map_pow,← hK,FiniteField.pow_card]
  exact le_antisymm hupper hlower

theorem quinticT_frobenius (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) :
    quinticT (4^j) (x^(4^j))=quinticT (4^j) x := by
  calc
    _ = (quinticT (4^j) x)^(4^j) := by
      unfold quinticT
      simp only [fourPower_add,← pow_mul,Nat.mul_comm]
    _ = _ := quinticT_fixed j x hcard

theorem quinticE2_frobenius (j : ℕ) (x : L)
    (hcard : Fintype.card L=(4^j)^5) :
    quinticE2 (4^j) (x^(4^j))=quinticE2 (4^j) x := by
  calc
    _ = (quinticE2 (4^j) x)^(4^j) := by
      unfold quinticE2
      simp only [fourPower_add,mul_pow,← pow_mul,Nat.mul_comm]
    _ = _ := quinticE2_fixed j x hcard

theorem additive_fourPower (ψ : L → ℂ) (hsquare : ∀ x, ψ (x^2)=ψ x)
    (j : ℕ) (x : L) : ψ (x^(4^j))=ψ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul]
    have he : (x^(4^j))^4=((x^(4^j))^2)^2 := by ring
    rw [he,hsquare,hsquare,ih]

theorem quinticQuadratic_frobenius (ψ : L → ℂ) (j : ℕ) (A B x : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B)
    (hsquare : ∀ x, ψ (x^2)=ψ x) :
    quinticQuadratic ψ (4^j) A B (x^(4^j))=
      quinticQuadratic ψ (4^j) A B x := by
  unfold quinticQuadratic
  have he : A*(x^(4^j))^3+B*quinticE2 (4^j) (x^(4^j))=
      (A*x^3+B*quinticE2 (4^j) x)^(4^j) := by
    rw [fourPower_add,mul_pow,mul_pow,hA,hB,quinticE2_fixed j x hcard,
      quinticE2_frobenius j x hcard,← pow_mul,← pow_mul,Nat.mul_comm (4^j) 3]
  rw [he,additive_fourPower ψ hsquare]

/-- Integer residue of the positive candidate (4^j)^2. -/
theorem fourPower_square_mod_five (j : ℕ) :
    ∃ k : ℤ, ((4 : ℤ)^j)^2=1+5*k := by
  induction j with
  | zero => exact ⟨0,by norm_num⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨3+16*k,?_⟩
    rw [pow_succ (4 : ℤ) j,mul_pow,hk]
    ring

/-- The exact signed count of the quadratic phase is 1 modulo 5.
The origin is separated; every other Frobenius orbit has length five. -/
theorem quinticGauss_integer_congruence (ψ : L → ℂ) (j : ℕ) (A B : L)
    (hcard : Fintype.card L=(4^j)^5)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) :
    ∃ k : ℤ, quinticGauss ψ j A B=1+5*(k : ℂ) := by
  classical
  let V : Finset L := traceZeroDomain j
  let q : L → ℂ := quinticQuadratic ψ (4^j) A B
  let P := V.filter (fun x => q x=1 ∧ x≠0)
  let M := V.filter (fun x => q x= -1)
  let f : L → L := fun x => x^(4^j)
  have hper : ∀ x, Function.IsPeriodicPt f 5 x := fun x =>
    quinticFrobenius_period j x hcard
  have hq0 : q 0=1 := quinticQuadratic_zero ψ j A B hzero
  have hq : ∀ x, q x=1 ∨ q x= -1 := fun x =>
    binary_character_values ψ hzero hadd _
  have hfv : ∀ x ∈ V, f x ∈ V := by
    intro x hx
    apply (mem_traceZeroDomain j _).mpr
    change quinticT (4^j) (x^(4^j))=0
    rw [quinticT_frobenius j x hcard]
    exact (mem_traceZeroDomain j x).mp hx
  have hfq : ∀ x, q (f x)=q x := fun x =>
    quinticQuadratic_frobenius ψ j A B x hcard hA hB hsquare
  have hP : 5 ∣ P.card := by
    apply periodFive_card_dvd f P hper
    · intro x hx
      obtain ⟨hxv,hxq,hx0⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hfv x hxv,(hfq x).trans hxq,pow_ne_zero _ hx0⟩
    · intro x hx
      obtain ⟨hxv,_,hx0⟩ := Finset.mem_filter.mp hx
      exact quintic_trace_zero_nonfixed j x hx0 ((mem_traceZeroDomain j x).mp hxv)
  have hM : 5 ∣ M.card := by
    apply periodFive_card_dvd f M hper
    · intro x hx
      obtain ⟨hxv,hxq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hfv x hxv,(hfq x).trans hxq⟩
    · intro x hx
      obtain ⟨hxv,hxq⟩ := Finset.mem_filter.mp hx
      have hx0 : x ≠ 0 := by
        intro he
        rw [he,hq0] at hxq
        norm_num at hxq
      exact quintic_trace_zero_nonfixed j x hx0 ((mem_traceZeroDomain j x).mp hxv)
  have hsum : quinticGauss ψ j A B=1+(P.card : ℂ)-(M.card : ℂ) := by
    change (∑ x ∈ V, q x)=_
    have he : ∀ x : L, q x=(if x=0 then (1 : ℂ) else 0)+
        (if q x=1 ∧ x≠0 then 1 else 0)-(if q x= -1 then 1 else 0) := by
      intro x
      by_cases hx : x=0
      · subst x
        norm_num [hq0]
      · rcases hq x with h | h <;> norm_num [h,hx]
    have hsum' : (∑ x ∈ V, q x)=∑ x ∈ V, ((if x=0 then (1 : ℂ) else 0)+
        (if q x=1 ∧ x≠0 then 1 else 0)-(if q x= -1 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact he x
    rw [hsum',Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have h0 : (0 : L) ∈ V := (mem_traceZeroDomain j 0).mpr (quinticT_zero j)
    have h₀ : (∑ x ∈ V, if x=0 then (1 : ℂ) else 0)=1 := by simp [h0]
    have h₁ : (∑ x ∈ V, if q x=1 ∧ x≠0 then (1 : ℂ) else 0)=(P.card : ℂ) := by
      rw [← Finset.sum_filter]
      simp [P]
    have h₂ : (∑ x ∈ V, if q x= -1 then (1 : ℂ) else 0)=(M.card : ℂ) := by
      rw [← Finset.sum_filter]
      simp [M]
    rw [h₀,h₁,h₂]
  obtain ⟨a,ha⟩ := hP
  obtain ⟨b,hb⟩ := hM
  refine ⟨(a : ℤ)-(b : ℤ),?_⟩
  rw [hsum,ha,hb]
  push_cast
  ring

/-- The complete flat quintic quadratic Gauss sum, with both the
magnitude and positive sign derived from the exact finite-field
expressions. Only field orders, the base embedding and character
laws are supplied. -/
theorem quinticGauss_value {K : Type*} [Field K] [Fintype K]
    (i : K →+* L) (ψ : L → ℂ) (j : ℕ) (A B : L)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hA : A^(4^j)=A) (hB : B^(4^j)=B)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    quinticGauss ψ j A B=
      if A=0 ∧ B=0 then ((4 : ℂ)^j)^4 else ((4 : ℂ)^j)^2 := by
  classical
  have hv := traceZero_card_of_fixed_card j hcard (quinticFixedDomain_card i j hj hK)
  by_cases hab : A=0 ∧ B=0
  · rw [if_pos hab]
    obtain ⟨rfl,rfl⟩ := hab
    unfold quinticGauss quinticQuadratic
    simp [hzero,hv]
  · rw [if_neg hab]
    have hab' : A≠0 ∨ B≠0 := by
      by_cases ha : A=0
      · exact Or.inr (fun hb => hab ⟨ha,hb⟩)
      · exact Or.inl ha
    let G := quinticGauss ψ j A B
    let P := ((4 : ℂ)^j)^2
    have hG : G^2=P^2 := by
      dsimp [G,P]
      rw [quinticGauss_square ψ j A B hcard hA hB hab' hzero hadd hsquare
        hnontrivial,hv]
      push_cast
      ring
    have hf : (G-P)*(G+P)=0 := by linear_combination hG
    rcases mul_eq_zero.mp hf with h | h
    · exact sub_eq_zero.mp h
    · have hneg : G= -P := by linear_combination h
      obtain ⟨k,hk⟩ := quinticGauss_integer_congruence ψ j A B hcard hA hB
        hzero hadd hsquare
      change G=1+5*(k : ℂ) at hk
      rw [hneg] at hk
      have hi : -((4 : ℤ)^j)^2=1+5*k := by
        dsimp [P] at hk
        exact_mod_cast hk
      obtain ⟨m,hm⟩ := fourPower_square_mod_five j
      rw [hm] at hi
      omega

end QuinticGaussSign
end ApnRigidity
