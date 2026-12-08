import ApnRigidity.CubicCounts
import ApnRigidity.KernelTransfer

open scoped BigOperators Classical

namespace ApnRigidity

section CharacterFilter
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Multiplicative character orthogonality, proved by reindexing multiplication
by an element at which the character is nontrivial. -/
theorem multiplicative_sum_zero (f : K → ℂ)
    (hmul : ∀ a b, f (a*b)=f a*f b)
    (c : K) (hc : c ≠ 0) (hn : f c ≠ 1) :
    (∑ x : K, f x)=0 := by
  classical
  let e : K ≃ K :=
    { toFun := fun x => c*x
      invFun := fun x => x/c
      left_inv := fun x => by field_simp [hc] <;> ring
      right_inv := fun x => by field_simp [hc] <;> ring }
  have hs := Equiv.sum_comp e f
  change (∑ x : K, f (c*x))=∑ x : K, f x at hs
  simp_rw [hmul] at hs
  rw [← Finset.mul_sum] at hs
  have hz : (f c-1)*(∑ x : K, f x)=0 := by
    linear_combination hs
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

theorem character_value_cube (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (y : K) (hy : y ≠ 0) : (χ y)^3=1 := by
  calc
    _ = (χ y*χ y)*χ y := by ring
    _ = χ ((y*y)*y) := by rw [hmul (y*y) y,hmul y y]
    _ = χ (y^3) := by congr 1; ring
    _ = 1 := hcube y hy

theorem cubic_character_square_sum_zero (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (c : K) (hc : c ≠ 0) (hn : χ c ≠ 1) :
    (∑ x : K, (χ x)^2)=0 := by
  have hp := character_value_cube χ hmul hcube c hc
  have hn2 : (χ c)^2 ≠ 1 := by
    intro he
    apply hn
    calc
      χ c = (χ c)^2*χ c := by rw [he,one_mul]
      _ = (χ c)^3 := by ring
      _ = 1 := hp
  exact multiplicative_sum_zero (fun x => (χ x)^2)
    (fun a b => by change (χ (a*b))^2=(χ a)^2*(χ b)^2; rw [hmul,mul_pow]) c hc hn2

/-- Count candidate for the cube map, including the zero fibre. -/
noncomputable def cubeCharacterCount (χ : K → ℂ) (y : K) : ℕ :=
  if y=0 then 1 else if χ y=1 then 3 else 0

theorem cubeCharacterCount_cast (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (y : K) :
    (cubeCharacterCount χ y : ℂ)=1+χ y+(χ y)^2 := by
  classical
  by_cases hy : y=0
  · simp [cubeCharacterCount,hy,hχ0]
  · by_cases he : χ y=1
    · simp [cubeCharacterCount,hy,he]
      <;> norm_num
    · have hp := character_value_cube χ hmul hcube y hy
      have hz : (χ y-1)*(1+χ y+(χ y)^2)=0 := by
        linear_combination hp
      have hs := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)
      simp [cubeCharacterCount,hy,he,hs]

theorem cubeRoots_zero_set :
    cubeRoots (0 : K)=({0} : Finset K) := by
  ext x
  simp only [mem_cubeRoots,Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hn
    exact (pow_ne_zero 3 hn) hx
  · rintro rfl
    simp

theorem cube_count_le_characterCount (χ : K → ℂ)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (ω y : K) (hω : ω^2+ω+1=0) :
    (cubeRoots y).card ≤ cubeCharacterCount χ y := by
  classical
  by_cases hy : y=0
  · subst y
    rw [cubeRoots_zero_set]
    simp [cubeCharacterCount]
  · by_cases hs : ∃ a : K, a^3=y
    · obtain ⟨a,ha⟩ := hs
      have ha0 : a ≠ 0 := by
        intro he
        apply hy
        simpa [he] using ha.symm
      have hχ : χ y=1 := by rw [← ha]; exact hcube a ha0
      have hcard : (cubeRoots y).card=3 := by
        rw [← ha]
        exact cubeRoots_card_three ω a hω ha0
      simp [hcard,cubeCharacterCount,hy,hχ]
    · have hempty : cubeRoots y=∅ := by
        ext a
        simp only [mem_cubeRoots,Finset.notMem_empty,iff_false]
        exact fun ha => hs ⟨a,ha⟩
      simp [hempty]

theorem sum_cube_root_cards_all :
    (∑ y : K, (cubeRoots y).card)=Fintype.card K := by
  classical
  simpa [cubeRoots] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset K) (Finset.univ : Finset K) (fun a => a^3))

/-- The actual cube-root cardinality equals 1+χ(y)+χ(y)^2 at every y.
The kernel of χ is not assumed to be the cube subgroup: that follows from
the inequality and equality of the global totals. -/
theorem cube_root_character_count (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (ω y : K) (hω : ω^2+ω+1=0) :
    ((cubeRoots y).card : ℂ)=1+χ y+(χ y)^2 := by
  classical
  obtain ⟨c,hc,hn⟩ := hnontrivial
  have hsumχ := multiplicative_sum_zero χ hmul c hc hn
  have hsumχ2 := cubic_character_square_sum_zero χ hmul hcube c hc hn
  have hsumcast : ((∑ z : K, cubeCharacterCount χ z : ℕ) : ℂ)=
      (Fintype.card K : ℂ) := by
    rw [Nat.cast_sum]
    simp_rw [cubeCharacterCount_cast χ hχ0 hmul hcube]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hsumχ,hsumχ2]
    simp
  have hsumW : (∑ z : K, cubeCharacterCount χ z)=Fintype.card K := by
    exact_mod_cast hsumcast
  have hle : ∀ z : K, (cubeRoots z).card ≤ cubeCharacterCount χ z :=
    fun z => cube_count_le_characterCount χ hcube ω z hω
  have he : (cubeRoots y).card=cubeCharacterCount χ y := by
    apply le_antisymm (hle y)
    by_contra hn'
    have hlt : (cubeRoots y).card < cubeCharacterCount χ y := by omega
    have hbad : (∑ z : K, (cubeRoots z).card)<∑ z : K, cubeCharacterCount χ z :=
      Finset.sum_lt_sum (fun z _ => hle z) ⟨y,Finset.mem_univ _,hlt⟩
    rw [sum_cube_root_cards_all,hsumW] at hbad
    exact (lt_irrefl _) hbad
  rw [he]
  exact cubeCharacterCount_cast χ hχ0 hmul hcube y

theorem resolvent_character_pair (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (q d y : K) (hq : q ≠ 0) (hy : y^2+d*y=q^3) :
    χ (y+d)=(χ y)^2 := by
  have hy0 : y ≠ 0 := by
    intro he
    have hz : q^3=0 := by simpa [he] using hy.symm
    exact (pow_ne_zero 3 hq) hz
  have hp : y*(y+d)=q^3 := by linear_combination hy
  have hprod : χ y*χ (y+d)=1 := by
    rw [← hmul,hp]
    exact hcube q hq
  have hc := character_value_cube χ hmul hcube y hy0
  have hχ : χ y ≠ 0 := by
    intro he
    rw [he,zero_mul] at hprod
    exact zero_ne_one hprod
  have hz : χ y*(χ (y+d)-(χ y)^2)=0 := by
    linear_combination hprod-hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hχ)

theorem resolvent_character_square_sum (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (q d : K) (hq : q ≠ 0) :
    (∑ y ∈ quadraticRoots d (q^3), (χ y)^2)=
      ∑ y ∈ quadraticRoots d (q^3), χ y := by
  classical
  have hmap : ∀ y : K, y ∈ quadraticRoots d (q^3) →
      y+d ∈ quadraticRoots d (q^3) := by
    intro y hy
    have h := (mem_quadraticRoots d (q^3) y).mp hy
    exact (mem_quadraticRoots d (q^3) (y+d)).mpr
      ((quadratic_root_iff d (q^3) y (y+d) h).mpr (Or.inr rfl))
  apply Finset.sum_bij (fun y _ => y+d)
  · exact hmap
  · intro a ha b hb he
    exact add_right_cancel he
  · intro b hb
    refine ⟨b+d,hmap b hb,?_⟩
    rw [add_assoc,add_self_charTwo,add_zero]
  · intro y hy
    exact (resolvent_character_pair χ hmul hcube q d y hq
      ((mem_quadraticRoots _ _ _).mp hy)).symm

/-- The signed cubic-root filter used immediately after the weighted
doubling transfer in §84.2, valid also for the repeated-root case d=0. -/
theorem cubic_character_filter (χ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (ω q d : K) (hω : ω^2+ω+1=0) (hq : q ≠ 0) :
    (∑ y ∈ quadraticRoots d (q^3), χ y)=
      ((cubicRoots q d).card : ℂ)-1 := by
  classical
  have hnat := cubic_filter_count ω q d hω hq
  have hcast : 2*((cubicRoots q d).card : ℂ)+
      ((quadraticRoots d (q^3)).card : ℂ)=
      2+∑ y ∈ quadraticRoots d (q^3), ((cubeRoots y).card : ℂ) := by
    exact_mod_cast hnat
  have hsum : (∑ y ∈ quadraticRoots d (q^3), ((cubeRoots y).card : ℂ))=
      ∑ y ∈ quadraticRoots d (q^3), (1+χ y+(χ y)^2) := by
    apply Finset.sum_congr rfl
    intro y _
    exact cube_root_character_count χ hχ0 hmul hcube hnontrivial ω y hω
  rw [hsum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    resolvent_character_square_sum χ hmul hcube q d hq] at hcast
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hcast
  linear_combination -hcast/2

/-- The full weighted kernel is reduced to cubic root counts.
The q=1 parameter is included, since the character filter covers d=0. -/
theorem kernelF_cubic_filter (χ ψ : K → ℂ)
    (hχ0 : χ 0=0)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (hχnontrivial : ∃ c : K, c ≠ 0 ∧ χ c ≠ 1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψnontrivial : ∃ t, ψ t ≠ 1)
    (ω γ : K) (hω : ω^2+ω+1=0) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    kernelF χ γ =
      ∑ q ∈ (Finset.univ.filter (fun q : K => q ≠ 0)),
        (1+ψ (q/γ^2))*χ q*
          (((cubicRoots q (γ*(q+1))).card : ℂ)-1) := by
  classical
  let T : Finset K := Finset.univ.filter (fun q : K => q ≠ 0)
  let W : K × K → ℂ := fun t => (1+ψ (t.1/γ^2))*χ (t.1*t.2)
  have hmap : ∀ p ∈ doublingTarget γ, p.1 ∈ T := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem_doublingTarget γ p).mp hp).1⟩
  calc
    kernelF χ γ = ∑ t ∈ doublingTarget γ, W t :=
      kernelF_weighted_transfer χ ψ hχ0 hmul hcube hzero hadd hsquare
        hψnontrivial γ hγ hγ1
    _ = ∑ q ∈ T, ∑ t ∈ (doublingTarget γ).filter (fun t => t.1=q), W t :=
      (Finset.sum_fiberwise_of_maps_to hmap W).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hqmem
      have hq : q ≠ 0 := (Finset.mem_filter.mp hqmem).2
      have he :
          (∑ t ∈ (doublingTarget γ).filter (fun t => t.1=q), W t)=
            ∑ y ∈ quadraticRoots (γ*(q+1)) (q^3), ((1+ψ (q/γ^2))*χ q)*χ y := by
        apply Finset.sum_bij (fun p _ => p.2)
        · intro p hp
          obtain ⟨hpt,hpq⟩ := Finset.mem_filter.mp hp
          exact (mem_quadraticRoots _ _ _).mpr
            (by simpa only [hpq] using ((mem_doublingTarget γ p).mp hpt).2)
        · intro p hp p' hp' hpp
          exact Prod.ext ((Finset.mem_filter.mp hp).2.trans
            (Finset.mem_filter.mp hp').2.symm) hpp
        · intro y hy
          refine ⟨(q,y),Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
          exact (mem_doublingTarget γ (q,y)).mpr
            ⟨hq,(mem_quadraticRoots _ _ _).mp hy⟩
        · intro p hp
          have hpq := (Finset.mem_filter.mp hp).2
          dsimp [W]
          rw [hpq,hmul q p.2]
          ring
      rw [he,← Finset.mul_sum,cubic_character_filter χ hχ0 hmul hcube hχnontrivial ω q
        (γ*(q+1)) hω hq]

end CharacterFilter
end ApnRigidity
