import ApnRigidity.QuinticDegree

open scoped BigOperators Classical
open Function

namespace ApnRigidity

section PeriodFive
variable {X : Type*} [Fintype X]

noncomputable def orbitFive (f : X → X) (x : X) : Finset X :=
  Finset.univ.image (fun i : Fin 5 => f^[((i : ℕ))] x)

theorem mem_orbitFive (f : X → X) (x y : X) :
    y ∈ orbitFive f x ↔ ∃ i : ℕ, i<5 ∧ f^[i] x=y := by
  classical
  unfold orbitFive
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact ⟨i.val,i.isLt,hi⟩
  · rintro ⟨i,hi,he⟩
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩

theorem self_mem_orbitFive (f : X → X) (x : X) :
    x ∈ orbitFive f x :=
  (mem_orbitFive f x x).mpr ⟨0,by decide,rfl⟩

theorem orbitFive_subset (f : X → X)
    (hp : ∀ x, Function.IsPeriodicPt f 5 x) (x y : X)
    (hy : y ∈ orbitFive f x) :
    orbitFive f y ⊆ orbitFive f x := by
  obtain ⟨i,hi,rfl⟩ := (mem_orbitFive f x y).mp hy
  intro z hz
  obtain ⟨k,hk,hz'⟩ := (mem_orbitFive f _ z).mp hz
  refine (mem_orbitFive f x z).mpr ⟨(k+i)%5,Nat.mod_lt _ (by decide),?_⟩
  rw [(hp x).iterate_mod_apply,Function.iterate_add_apply,hz']

theorem orbitFive_eq_of_mem (f : X → X)
    (hp : ∀ x, Function.IsPeriodicPt f 5 x) (x y : X)
    (hy : y ∈ orbitFive f x) :
    orbitFive f y=orbitFive f x := by
  apply Finset.Subset.antisymm (orbitFive_subset f hp x y hy)
  apply orbitFive_subset f hp y x
  obtain ⟨i,hi,he⟩ := (mem_orbitFive f x y).mp hy
  refine (mem_orbitFive f y x).mpr ⟨(5-i)%5,Nat.mod_lt _ (by decide),?_⟩
  rw [(hp y).iterate_mod_apply,← he,← Function.iterate_add_apply,
    Nat.sub_add_cancel hi.le]
  exact hp x

theorem orbitFive_card (f : X → X) (x : X)
    (hp : Function.IsPeriodicPt f 5 x) (hn : f x ≠ x) :
    (orbitFive f x).card=5 := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hper := Function.minimalPeriod_eq_prime hp hn
  have hinj : Function.Injective (fun i : Fin 5 => f^[((i : ℕ))] x) := by
    intro i k he
    apply Fin.ext
    apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show (i : ℕ)<Function.minimalPeriod f x by rw [hper]; exact i.isLt)
      (show (k : ℕ)<Function.minimalPeriod f x by rw [hper]; exact k.isLt)).mp
    exact he
  unfold orbitFive
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- A finite set invariant under a map of period five, with no fixed
points, is partitioned into fibres of size five by the orbit map. -/
theorem periodFive_card_dvd (f : X → X) (S : Finset X)
    (hp : ∀ x, Function.IsPeriodicPt f 5 x)
    (hclosed : ∀ x ∈ S, f x ∈ S)
    (hn : ∀ x ∈ S, f x ≠ x) :
    5 ∣ S.card := by
  classical
  let I := S.image (orbitFive f)
  have hc : ∀ x ∈ S, ∀ n : ℕ, f^[n] x ∈ S := by
    intro x hx n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ ih
  have hF : ∀ O ∈ I, (S.filter (fun x => orbitFive f x=O)).card=5 := by
    intro O hO
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hO
    have he : S.filter (fun y => orbitFive f y=orbitFive f x)=orbitFive f x := by
      ext y
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_,h⟩
        rw [← h]
        exact self_mem_orbitFive f y
      · intro hy
        refine ⟨?_,orbitFive_eq_of_mem f hp x y hy⟩
        obtain ⟨i,_,hi⟩ := (mem_orbitFive f x y).mp hy
        rw [← hi]
        exact hc x hx i
    rw [he,orbitFive_card f x (hp x) (hn x hx)]
  have he : S.card=∑ O ∈ I, (S.filter (fun x => orbitFive f x=O)).card :=
    Finset.card_eq_sum_card_image (orbitFive f) S
  refine ⟨I.card,?_⟩
  calc
    S.card = ∑ O ∈ I, (5 : ℕ) := by
      rw [he]
      exact Finset.sum_congr rfl hF
    _ = _ := by simp [Nat.mul_comm]

end PeriodFive
end ApnRigidity
