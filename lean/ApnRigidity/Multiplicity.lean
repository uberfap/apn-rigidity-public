import ApnRigidity.ArtinSchreier
import ApnRigidity.WeightedTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod

open scoped BigOperators Classical

namespace ApnRigidity

section Multiplicity
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_eq_zero' : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

def doublingRelation (γ q Y : K) (p : K × K) : Prop :=
  ∃ m n : K,
    p.2^2+γ*(p.1+1)*p.2=p.1^3 ∧
    γ*(p.1+1)*m=p.1^2+γ*p.2 ∧
    n=p.2+m*p.1 ∧ q=m^2+γ*m ∧
    Y=m*q+n+γ*(q+1)

noncomputable def doublingFibre (γ q Y : K) : Finset (K × K) := by
  classical
  exact Finset.univ.filter (doublingRelation γ q Y)

@[simp] theorem mem_doublingFibre (γ q Y : K) (p : K × K) :
    p ∈ doublingFibre γ q Y ↔ doublingRelation γ q Y p := by
  classical
  simp [doublingFibre]

/-- Projection onto the first coordinate is a bijection on each
ordinary rational inverse fibre. -/
theorem ordinary_fibre_card (γ q Y r : K)
    (hγ : γ ≠ 0) (hq : q ≠ 1) (hr : r^2=q)
    (hY : Y^2+γ*(q+1)*Y=q^3) :
    (doublingFibre γ q Y).card =
      (quadraticRoots (γ*(1+r)) (γ*r)).card := by
  classical
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨m,n,hc,hm,_,hq',_⟩ := (mem_doublingFibre γ q Y p).mp hp
    have hc' := doubling_coordinate γ p.1 p.2 m q hc hm hq'
    have h := (doubling_inverse_quadratic γ p.1 r q hr).mp hc'
    apply (mem_quadraticRoots _ _ _).mpr
    linear_combination h - γ*r*(two_eq_zero' (K:=K))
  · intro p hp p' hp' he
    have hpR := (mem_doublingFibre γ q Y p).mp hp
    obtain ⟨m,n,hc,hm,_,hq',_⟩ := hpR
    have hc' := doubling_coordinate γ p.1 p.2 m q hc hm hq'
    obtain ⟨y,hy,hu⟩ := ordinary_inverse_fibre γ p.1 q Y hγ hq hc' hY
    have hp2 : p.2=y := hu p.2 ((mem_doublingFibre γ q Y p).mp hp)
    have hp2' : p'.2=y := by
      apply hu
      have hh := (mem_doublingFibre γ q Y p').mp hp'
      simpa only [doublingRelation, ← he] using hh
    exact Prod.ext he (hp2.trans hp2'.symm)
  · intro w hw
    have hw' := (mem_quadraticRoots _ _ _).mp hw
    have hc' : q*(γ*(w+1))^2=(w*(w+γ))^2 := by
      apply (doubling_inverse_quadratic γ w r q hr).mpr
      linear_combination hw' + γ*r*(two_eq_zero' (K:=K))
    obtain ⟨y,hy,_⟩ := ordinary_inverse_fibre γ w q Y hγ hq hc' hY
    exact ⟨(w,y),(mem_doublingFibre γ q Y (w,y)).mpr hy,rfl⟩

/-- At the image (1,1) the unique first coordinate w is a square
root of γ. All rational source second coordinates are counted. -/
theorem exceptional_fibre_card (γ w : K)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hw : w^2=γ) :
    (doublingFibre γ 1 1).card =
      (quadraticRoots (γ*(w+1)) (w^3)).card := by
  classical
  have hfirst : ∀ p : K × K, p ∈ doublingFibre γ 1 1 → p.1=w := by
    intro p hp
    have h := (exceptional_inverse_fibre γ p.1 p.2 hγ hγ1).mp
      (by simpa only [doublingRelation, mul_one] using (mem_doublingFibre γ 1 1 p).mp hp)
    exact eq_of_square_eq_charTwo (h.1.trans hw.symm)
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    have h := (exceptional_inverse_fibre γ p.1 p.2 hγ hγ1).mp
      (by simpa only [doublingRelation, mul_one] using (mem_doublingFibre γ 1 1 p).mp hp)
    apply (mem_quadraticRoots _ _ _).mpr
    simpa only [hfirst p hp] using h.2
  · intro p hp p' hp' he
    exact Prod.ext ((hfirst p hp).trans (hfirst p' hp').symm) he
  · intro y hy
    refine ⟨(w,y),?_,rfl⟩
    apply (mem_doublingFibre γ 1 1 (w,y)).mpr
    have h := (exceptional_inverse_fibre γ w y hγ hγ1).mpr
      ⟨hw,(mem_quadraticRoots _ _ _).mp hy⟩
    simpa only [doublingRelation, Prod.fst, Prod.snd, mul_one] using h

/-- The two normalized ordinary splitting parameters differ by
q/γ². -/
theorem ordinary_splitting_parameters (γ q : K)
    (hγ : γ ≠ 0) (hq : q ≠ 1) :
    q/(γ*(q+1))^2 + q^3/(γ*(q+1))^2 = q/γ^2 := by
  have hq1 := add_one_ne_zero_charTwo hq
  have h₂ : (2 : K) = 0 := two_eq_zero'
  have hp : q+q^3=q*(q+1)^2 := by
    linear_combination -(q^2)*h₂
  rw [← add_div,hp]
  field_simp [hγ,hq1] <;> ring

theorem inverse_splitting_square (γ r q : K)
    (hγ : γ ≠ 0) (hr1 : r ≠ 1) (hr : r^2=q) :
    (γ*r/(γ*(1+r))^2)^2=q/(γ*(q+1))^2 := by
  have hrp : 1+r ≠ 0 := by
    simpa only [add_comm] using add_one_ne_zero_charTwo hr1
  have hq1 : q ≠ 1 := by
    intro h
    apply hr1
    apply eq_of_square_eq_charTwo
    rw [hr,h,one_pow]
  have hqp := add_one_ne_zero_charTwo hq1
  have hp : (1+r)^2=q+1 := by
    rw [square_add_charTwo,hr,one_pow,add_comm]
  calc
    _ = (γ*r)^2/((γ*(1+r))^2)^2 := by rw [div_pow]
    _ = (γ^2*q)/(γ^2*(q+1))^2 := by
      rw [mul_pow γ r 2,hr,mul_pow γ (1+r) 2,hp]
    _ = _ := by field_simp [hγ,hqp] <;> ring

/-- The exact multiplicity of the ordinary inverse fibre, expressed
in terms of the canonical binary additive sign. -/
theorem ordinary_fibre_multiplicity (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (γ q Y r : K) (hγ : γ ≠ 0) (hq : q ≠ 1) (hr : r^2=q)
    (hY : Y^2+γ*(q+1)*Y=q^3) :
    ((doublingFibre γ q Y).card : ℂ)=1+ψ (q/γ^2) := by
  have hr1 : r ≠ 1 := by
    intro h
    apply hq
    simpa [h] using hr.symm
  have hb : γ*(1+r) ≠ 0 := mul_ne_zero hγ
    (by simpa only [add_comm] using add_one_ne_zero_charTwo hr1)
  have hc : γ*(q+1) ≠ 0 := mul_ne_zero hγ (add_one_ne_zero_charTwo hq)
  have hsplit : ψ (q^3/(γ*(q+1))^2)=1 := by
    apply (artinSchreier_iff_character_one ψ hzero hadd hsquare hnontrivial _).mp
    exact (quadratic_as_iff _ _ hc).mp ⟨Y,hY⟩
  have hnorm := inverse_splitting_square γ r q hγ hr1 hr
  have hp : ψ (γ*r/(γ*(1+r))^2)=ψ (q/(γ*(q+1))^2) := by
    rw [← hsquare (γ*r/(γ*(1+r))^2),hnorm]
  have hphase : ψ (q/γ^2)=ψ (q/(γ*(q+1))^2) := by
    rw [← ordinary_splitting_parameters γ q hγ hq,hadd,hsplit,mul_one]
  rw [ordinary_fibre_card γ q Y r hγ hq hr hY,
    quadratic_card_character ψ hzero hadd hsquare hnontrivial _ _ hb,hp,← hphase]

/-- The exceptional splitting parameter has the same additive
character as 1/γ², with no division by a vanishing image slope. -/
theorem exceptional_splitting_phase (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x)
    (γ w : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hw : w^2=γ) :
    ψ (w^3/(γ*(w+1))^2)=ψ (1/γ^2) := by
  have hw0 : w ≠ 0 := by
    intro he
    apply hγ
    simpa [he] using hw.symm
  have hw1 : w ≠ 1 := by
    intro he
    apply hγ1
    simpa [he] using hw.symm
  have hwp := add_one_ne_zero_charTwo hw1
  have h₂ : (2 : K) = 0 := two_eq_zero'
  have he : w^3/(γ*(w+1))^2=1/w+1/(w+1)+(1/(w+1))^2 := by
    have hnum : (w+1)^2+w*(w+1)+w=1 := by
      linear_combination (w^2+2*w)*h₂
    calc
      _ = 1/(w*(w+1)^2) := by
        rw [← hw]
        field_simp [hw0,hwp] <;> ring
      _ = ((w+1)^2+w*(w+1)+w)/(w*(w+1)^2) := by rw [hnum]
      _ = _ := by field_simp [hw0,hwp] <;> ring
  have hh : ψ (1/w+1/(w+1)+(1/(w+1))^2)=ψ (1/w) := by
    rw [add_assoc, hadd (1/w), hadd (1/(w+1)), hsquare, ← hadd, add_self_charTwo, hzero, mul_one]
  have hs : (1/w)^2=1/γ := by rw [div_pow,one_pow,hw]
  have hs' : (1/γ)^2=1/γ^2 := by rw [div_pow,one_pow]
  rw [he,hh,← hsquare (1/w),hs,← hsquare (1/γ),hs']

theorem exceptional_fibre_multiplicity (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1)
    (γ w : K) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hw : w^2=γ) :
    ((doublingFibre γ 1 1).card : ℂ)=1+ψ (1/γ^2) := by
  have hw1 : w ≠ 1 := by
    intro he
    apply hγ1
    simpa [he] using hw.symm
  have hb : γ*(w+1) ≠ 0 := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
  rw [exceptional_fibre_card γ w hγ hγ1 hw,
    quadratic_card_character ψ hzero hadd hsquare hnontrivial _ _ hb,
    exceptional_splitting_phase ψ hzero hadd hsquare γ w hγ hγ1 hw]

end Multiplicity
end ApnRigidity
