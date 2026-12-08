import ApnRigidity.GaussSign
import ApnRigidity.OrdinaryCorrelation
import ApnRigidity.SignedRatio

open scoped BigOperators Classical

namespace ApnRigidity

section GoldMoment
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_gm : (2 : K)=0 := by
  simpa using CharP.cast_eq_zero K 2

def goldRadicalCoefficient (c v : K) : K := c^2*v^4+c*v

/-- The polar phase can be written with no square-root operation:
square the first mixed term, then use additive-character invariance. -/
theorem gold_polar_phase (ψ : K → ℂ)
    (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (c d x v : K) :
    ψ (c*(x+v)^3+d*(x+v))=
      ψ (c*x^3+d*x)*ψ (c*v^3+d*v)*
        ψ (goldRadicalCoefficient c v*x^2) := by
  have hc : (x+v)^3=x^3+v^3+v^2*x+v*x^2 := by
    linear_combination (x^2*v+x*v^2)*two_zero_gm (K:=K)
  have he : c*(x+v)^3+d*(x+v)=
      (c*x^3+d*x)+(c*v^3+d*v)+(c*v^2*x+c*v*x^2) := by
    rw [hc]
    ring
  have hr : ψ (c*v^2*x+c*v*x^2)=
      ψ (goldRadicalCoefficient c v*x^2) := by
    have h : goldRadicalCoefficient c v*x^2=(c*v^2*x)^2+c*v*x^2 := by
      unfold goldRadicalCoefficient
      ring
    rw [h,hadd,hadd,hsquare]
  rw [he,hadd ((c*x^3+d*x)+(c*v^3+d*v)) _,hadd (c*x^3+d*x) _,hr]

theorem goldRadical_zero_iff (c v : K) (hc : c ≠ 0) :
    goldRadicalCoefficient c v=0 ↔ v=0 ∨ v^3=1/c := by
  have he : goldRadicalCoefficient c v=c*v*(c*v^3+1) := by
    unfold goldRadicalCoefficient
    ring
  rw [he,mul_eq_zero,mul_eq_zero]
  have h : c*v^3+1=0 ↔ v^3=1/c := by
    constructor
    · intro hz
      apply (eq_div_iff hc).mpr
      linear_combination hz-two_zero_gm (K:=K)
    · intro hz
      rw [hz,mul_comm c,div_mul_cancel₀ _ hc,add_self_charTwo]
  simp [hc,h]

/-- At fixed v the square-Frobenius polar sum is ordinary additive
orthogonality. -/
theorem gold_polar_sum (ψ : K → ℂ) (c v : K)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hnontrivial : ∃ t, ψ t ≠ 1) :
    (∑ x : K, ψ (goldRadicalCoefficient c v*x^2))=
      if goldRadicalCoefficient c v=0 then (Fintype.card K : ℂ) else 0 := by
  classical
  let e : K ≃ K := Equiv.ofBijective (fun x : K => x^2)
    ⟨fun _ _ h => eq_of_square_eq_charTwo h,square_surjective_charTwo⟩
  have hs := Equiv.sum_comp e (fun x : K => ψ (goldRadicalCoefficient c v*x))
  change (∑ x : K, ψ (goldRadicalCoefficient c v*x^2))=
    ∑ x : K, ψ (goldRadicalCoefficient c v*x) at hs
  rw [hs]
  by_cases h : goldRadicalCoefficient c v=0
  · simp [h,hzero]
  · rw [if_neg h]
    exact additive_sum_zero_scaled ψ hadd hnontrivial _ h

/-- A cubic identity for the full Gold sum, sufficient for the
trace-zero contribution without its signed multiplicity table. -/
theorem goldW_cube_radical (ψ : K → ℂ) (c d : K)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (goldW ψ c d)^3=
      (Fintype.card K : ℂ)*
      ((Finset.univ.filter (fun v : K => goldRadicalCoefficient c v=0)).card : ℂ)*
      goldW ψ c d := by
  classical
  let W := goldW ψ c d
  let q : K → ℂ := fun x => ψ (c*x^3+d*x)
  let R : Finset K := Finset.univ.filter (fun v => goldRadicalCoefficient c v=0)
  have hq : ∀ x : K, (q x)^2=1 := by
    intro x
    dsimp [q]
    rw [pow_two,← hadd,add_self_charTwo,hzero]
  have hW : W=∑ x : K, q x := rfl
  have hsq : W^2=(Fintype.card K : ℂ)*(∑ v ∈ R, q v) := by
    rw [hW,pow_two,Finset.sum_mul]
    have he : (∑ x : K, q x*(∑ y : K, q y))=
        ∑ x : K, ∑ v : K, q v*ψ (goldRadicalCoefficient c v*x^2) := by
      apply Finset.sum_congr rfl
      intro x _
      have ht := Equiv.sum_comp (translationEquivOC x) q
      change (∑ v : K, q (v+x))=∑ y : K, q y at ht
      rw [← ht,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      change q x*ψ (c*(v+x)^3+d*(v+x))=_
      rw [add_comm v x,gold_polar_phase ψ hadd hsquare c d x v]
      change q x*(q x*q v*ψ (goldRadicalCoefficient c v*x^2))=_
      calc
        _=(q x)^2*(q v*ψ (goldRadicalCoefficient c v*x^2)) := by ring
        _=_ := by rw [hq,one_mul]
    rw [he,Finset.sum_comm,Finset.mul_sum]
    unfold R
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.mul_sum,gold_polar_sum ψ c v hzero hadd hnontrivial]
    by_cases h : goldRadicalCoefficient c v=0 <;> simp [h,mul_comm]
  have hrad : ∀ v ∈ R, q v*W=W := by
    intro v hv
    have hz := (Finset.mem_filter.mp hv).2
    have ht := Equiv.sum_comp (translationEquivOC v) q
    change (∑ x : K, q (x+v))=∑ x : K, q x at ht
    have he : ∀ x : K, q (x+v)=q v*q x := by
      intro x
      dsimp [q]
      rw [gold_polar_phase ψ hadd hsquare c d x v,hz,zero_mul,hzero,mul_one,mul_comm]
    simp_rw [he] at ht
    rw [← Finset.mul_sum,← hW] at ht
    exact ht
  change W^3=(Fintype.card K : ℂ)*(R.card : ℂ)*W
  rw [show W^3=W^2*W by ring,hsq,mul_assoc,Finset.sum_mul]
  have hsum : (∑ v ∈ R, q v*W)=(R.card : ℂ)*W := by
    calc
      _=∑ _v ∈ R, W := Finset.sum_congr rfl hrad
      _=_ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [hsum]
  ring

/-- For nonzero c the radical cardinality is four on cubes and one
on noncubes. This uses the already certified cubic root count. -/
theorem goldRadical_card (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hnontrivial : ∃ t : K, t ≠ 0 ∧ χ t ≠ 1)
    (ω c : K) (hω : ω^2+ω+1=0) (hc : c ≠ 0) :
    ((Finset.univ.filter (fun v : K => goldRadicalCoefficient c v=0)).card : ℂ)=
      if χ c=1 then 4 else 1 := by
  classical
  have hset : Finset.univ.filter (fun v : K => goldRadicalCoefficient c v=0)=
      insert 0 (cubeRoots (1/c)) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_cubeRoots]
    exact goldRadical_zero_iff c v hc
  have h0 : (0 : K) ∉ cubeRoots (1/c) := by
    rw [mem_cubeRoots]
    simp [hc,hc.symm]
  rw [hset,Finset.card_insert_of_notMem h0,Nat.cast_add,Nat.cast_one,
    cube_root_character_count χ hχ0 hmul hcube hnontrivial ω (1/c) hω]
  have h3 := character_value_cube χ hmul hcube c hc
  have h4 : ((χ c)^2)^2=χ c := by linear_combination χ c*h3
  rw [cubic_character_div χ hχ0 hmul hcube,cubic_character_one χ hcube,one_mul,h4]
  have he := cubic_character_pair_indicator χ hχ0 hmul hcube c
  rw [if_neg hc] at he
  by_cases h : χ c=1
  · norm_num [h]
  · rw [if_neg h] at he ⊢
    linear_combination he

/-- The exact cubic relation needed in section 80, valid without
enumerating the signed values. -/
theorem goldW_cube_character (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ t : K, t ≠ 0 ∧ χ t ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω c d : K) (hω : ω^2+ω+1=0) (hc : c ≠ 0) :
    (goldW ψ c d)^3=(if χ c=1 then 4 else 1)*
      (Fintype.card K : ℂ)*goldW ψ c d := by
  rw [goldW_cube_radical ψ c d hzero hadd hsquare hψnontrivial,
    goldRadical_card χ hχ0 hmul hcube hχnontrivial ω c hω hc]
  ring

end GoldMoment
end ApnRigidity
