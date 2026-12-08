import ApnRigidity.Fibres
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic

open scoped BigOperators Classical

namespace ApnRigidity

section ArtinSchreier
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Every normalized additive character of a field of characteristic two
takes values in the two-element subgroup of complex units. -/
theorem binary_character_values (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (x : K) : ψ x=1 ∨ ψ x= -1 := by
  have hs : ψ x*ψ x=1 := by
    rw [← hadd, add_self_charTwo, hzero]
  have hp : (ψ x-1)*(ψ x+1)=0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h

/-- Frobenius invariance selects the canonical binary additive character.
For any nontrivial such character its kernel is exactly the image of
the Artin–Schreier map. The converse is proved by counting, not assumed. -/
theorem artinSchreier_iff_character_one (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x)
    (hnontrivial : ∃ t, ψ t ≠ 1) (u : K) :
    (∃ z : K, z^2+z=u) ↔ ψ u=1 := by
  classical
  let I : Finset K := Finset.univ.image (fun z : K => z^2+z)
  let P : Finset K := Finset.univ.filter (fun x => ψ x=1)
  let M : Finset K := Finset.univ.filter (fun x => ψ x= -1)
  have hI : ∀ x : K, x ∈ I ↔ ∃ z : K, z^2+z=x := by
    intro x
    simp [I]
  have hP : ∀ x : K, x ∈ P ↔ ψ x=1 := by
    intro x
    simp [P]
  have hM : ∀ x : K, x ∈ M ↔ ψ x= -1 := by
    intro x
    simp [M]
  have hsub : I ⊆ P := by
    intro x hx
    obtain ⟨z,rfl⟩ := (hI x).mp hx
    apply (hP _).mpr
    rw [hadd, hsquare, ← hadd, add_self_charTwo, hzero]
  obtain ⟨t,ht⟩ := hnontrivial
  have ht' : ψ t= -1 := (binary_character_values ψ hzero hadd t).resolve_left ht
  have hpm : P.card=M.card := by
    apply Finset.card_bij (fun x _ => x+t)
    · intro x hx
      apply (hM _).mpr
      rw [hadd, (hP x).mp hx, ht', one_mul]
    · intro x hx y hy he
      exact add_right_cancel he
    · intro y hy
      have hy' : ψ (y+t)=1 := by
        rw [hadd, (hM y).mp hy, ht']
        ring
      refine ⟨y+t,(hP _).mpr hy',?_⟩
      rw [add_assoc,add_self_charTwo,add_zero]
  have hu : P ∪ M = (Finset.univ : Finset K) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, hP, hM]
    exact binary_character_values ψ hzero hadd x
  have hd : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have he : (1 : ℂ) = -1 := ((hP x).mp hx).symm.trans ((hM x).mp hy)
    exact (by norm_num : (1 : ℂ) ≠ -1) he
  have hpc : (Finset.univ : Finset K).card = P.card+P.card := by
    rw [← hu, Finset.card_union_of_disjoint hd, ← hpm]
  have hic : (Finset.univ : Finset K).card = I.card*2 := by
    calc
      _ = ∑ x ∈ I, (Finset.univ.filter (fun z : K => z^2+z=x)).card :=
        Finset.card_eq_sum_card_image (fun z : K => z^2+z) Finset.univ
      _ = ∑ x ∈ I, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hex := (hI x).mp hx
        have hroots : (quadraticRoots (1 : K) x).card=2 := by
          rw [quadraticRoots_card 1 x one_ne_zero]
          have hex' : ∃ a : K, a^2+1*a=x := by simpa only [one_mul] using hex
          rw [if_pos hex']
        simpa [quadraticRoots] using hroots
      _ = _ := by simp [Nat.mul_comm]
  have hle : P.card ≤ I.card := by omega
  have heq : I=P := Finset.eq_of_subset_of_card_le hsub hle
  rw [← hP u, ← heq, hI]

/-- The cardinality of a separable rational quadratic fibre is exactly
one plus the additive sign of its normalized constant coefficient. -/
theorem quadratic_card_character (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x)
    (hnontrivial : ∃ t, ψ t ≠ 1)
    (b c : K) (hb : b ≠ 0) :
    ((quadraticRoots b c).card : ℂ) = 1+ψ (c/b^2) := by
  classical
  have h := quadraticRoots_card_of_as (fun t => ψ t=1)
    (fun t => (artinSchreier_iff_character_one ψ hzero hadd hsquare hnontrivial t).symm)
    b c hb
  by_cases hp : ψ (c/b^2)=1
  · rw [if_pos hp] at h
    rw [h,hp]
    norm_num
  · have hm := (binary_character_values ψ hzero hadd (c/b^2)).resolve_left hp
    rw [if_neg hp] at h
    rw [h,hm]
    norm_num

end ArtinSchreier
end ApnRigidity
