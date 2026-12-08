import ApnRigidity.CubicFilter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators Classical

namespace ApnRigidity

section CubicCounts
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem two_zero_counts : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

noncomputable def cubicRoots (q d : K) : Finset K :=
  Finset.univ.filter (fun t => t^3+q*t=d)

noncomputable def cubeRoots (y : K) : Finset K :=
  Finset.univ.filter (fun a => a^3=y)

@[simp] theorem mem_cubicRoots (q d t : K) :
    t ∈ cubicRoots q d ↔ t^3+q*t=d := by simp [cubicRoots]

@[simp] theorem mem_cubeRoots (y a : K) :
    a ∈ cubeRoots y ↔ a^3=y := by simp [cubeRoots]

theorem cube_lift_quadratic (a q : K) (ha : a ≠ 0) :
    a^2+(a+q/a)*a=q := by
  have hdiv : q/a*a=q := by field_simp [ha]
  rw [add_mul,hdiv,← pow_two,← add_assoc,add_self_charTwo,zero_add]

/-- At every split nonzero resolvent parameter the two root sets
are bijective: choose either one of the rational resolvent roots. -/
theorem split_cubic_root_card (q d y : K)
    (hq : q ≠ 0) (hd : d ≠ 0) (hy : y^2+d*y=q^3) :
    (cubicRoots q d).card=(cubeRoots y).card := by
  classical
  have hy0 : y ≠ 0 := by
    intro he
    have hz : q^3=0 := by simpa [he] using hy.symm
    exact (pow_ne_zero 3 hq) hz
  have ha0 : ∀ a : K, a^3=y → a ≠ 0 := by
    intro a ha he
    apply hy0
    simpa [he] using ha.symm
  symm
  apply Finset.card_bij (fun a _ => a+q/a)
  · intro a ha
    exact (mem_cubicRoots _ _ _).mpr
      (cube_to_cubic q d y a hy0 hy ((mem_cubeRoots _ _).mp ha))
  · intro a ha b hb he
    have hac := (mem_cubeRoots _ _).mp ha
    have hbc := (mem_cubeRoots _ _).mp hb
    have ht := cube_to_cubic q d y a hy0 hy hac
    obtain ⟨z,hz,hu⟩ := cubic_root_lift_unique q d y (a+q/a) hd hy ht
    have ha' := hu a ⟨cube_lift_quadratic a q (ha0 a hac),hac⟩
    have hb' := hu b ⟨by rw [he]; exact cube_lift_quadratic b q (ha0 b hbc),hbc⟩
    exact ha'.trans hb'.symm
  · intro t ht
    obtain ⟨a,ha,hac⟩ := cubic_to_cube q d y t hd hy ((mem_cubicRoots _ _ _).mp ht)
    refine ⟨a,(mem_cubeRoots _ _).mpr hac,?_⟩
    have hn := ha0 a hac
    have hdiv : q/a*a=q := by field_simp [hn]
    apply mul_right_cancel₀ hn
    rw [add_mul,hdiv,← pow_two]
    linear_combination -ha+a^2*(two_zero_counts (K:=K))

theorem nonsplit_cubic_card_le_one (ω q d : K)
    (hω : ω^2+ω+1=0) (hn : ¬ ∃ y : K, y^2+d*y=q^3) :
    (cubicRoots q d).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  by_contra he
  exact hn (two_cubic_roots_force_resolvent ω q d t u hω
    ((mem_cubicRoots _ _ _).mp ht) ((mem_cubicRoots _ _ _).mp hu) he)

/-- The three rational cube roots of a nonzero cube. -/
theorem cubeRoots_card_three (ω a : K) (hω : ω^2+ω+1=0) (ha : a ≠ 0) :
    (cubeRoots (a^3)).card=3 := by
  classical
  have h₂ : (2 : K) = 0 := two_zero_counts
  have hωq : ω^2+ω=1 := by linear_combination hω-h₂
  have hω0 : ω ≠ 0 := by
    intro he
    have h : (0 : K)=1 := by simpa [he] using hωq
    exact zero_ne_one h
  have hω1 : ω ≠ 1 := by
    intro he
    have h : (0 : K)=1 := by simpa only [he,one_pow,add_self_charTwo] using hωq
    exact zero_ne_one h
  have hquad : (ω*a)^2+a*(ω*a)=a^2 := by
    linear_combination a^2*hωq
  have hset : cubeRoots (a^3)=({a,ω*a,ω*a+a} : Finset K) := by
    ext x
    simp only [mem_cubeRoots,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hx
      have hp : (x+a)*(x^2+a*x+a^2)=0 := by
        linear_combination hx+(a^3+a*x^2+a^2*x)*h₂
      rcases mul_eq_zero.mp hp with he | he
      · left
        linear_combination he-a*h₂
      · right
        apply (quadratic_root_iff a (a^2) (ω*a) x hquad).mp
        linear_combination he-a^2*h₂
    · rintro (rfl | hx)
      · rfl
      · have hh := (quadratic_root_iff a (a^2) (ω*a) x hquad).mpr hx
        have hp := cubic_quadratic_power a (a^2) x hh
        rw [add_self_charTwo,zero_mul,zero_add] at hp
        calc
          x^3 = a^2*a := hp
          _ = a^3 := by ring
  have h1 : a ≠ ω*a := by
    intro h
    apply hω1
    apply mul_right_cancel₀ ha
    simpa only [one_mul] using h.symm
  have h2 : a ≠ ω*a+a := by
    intro h
    have hz : ω*a=0 := by linear_combination -h
    exact (mul_ne_zero hω0 ha) hz
  have h3 : ω*a ≠ ω*a+a := by
    intro h
    apply ha
    linear_combination -h
  rw [hset,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  · simp [h3]
  · simp [h1,h2]

theorem cubicRoots_zero_card (q r : K) (hq : q ≠ 0) (hr : r^2=q) :
    (cubicRoots q 0).card=2 := by
  classical
  have hr0 : r ≠ 0 := by
    intro h
    apply hq
    simpa [h] using hr.symm
  have hset : cubicRoots q 0=({0,r} : Finset K) := by
    ext x
    simp only [mem_cubicRoots,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hx
      have hp : x*(x^2+q)=0 := by linear_combination hx
      rcases mul_eq_zero.mp hp with he | he
      · exact Or.inl he
      · right
        apply eq_of_square_eq_charTwo
        rw [hr]
        linear_combination he-q*(two_zero_counts (K:=K))
    · rintro (rfl | rfl)
      · simp
      · linear_combination x*hr+q*x*(two_zero_counts (K:=K))
  rw [hset,Finset.card_insert_of_notMem,Finset.card_singleton]
  simp [Ne.symm hr0]

theorem resolvent_zero_set (q r : K) (hr : r^2=q) :
    quadraticRoots 0 (q^3)=({r^3} : Finset K) := by
  classical
  have hh : (r^3)^2=q^3 := by calc
    _=(r^2)^3 := by ring
    _=q^3 := by rw [hr]
  ext y
  simp only [mem_quadraticRoots,zero_mul,add_zero,Finset.mem_singleton]
  constructor
  · intro hy
    exact eq_of_square_eq_charTwo (hy.trans hh.symm)
  · rintro rfl
    exact hh

/-- Summing the resolvent fibres over all parameters counts every
nonzero y exactly once, with any supplied natural-number weight. -/
theorem sum_resolvent_weights (q : K) (hq : q ≠ 0) (f : K → ℕ) :
    (∑ d : K, ∑ y ∈ quadraticRoots d (q^3), f y)=
      ∑ y ∈ (Finset.univ.filter (fun y : K => y ≠ 0)), f y := by
  classical
  unfold quadraticRoots
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y=0
  · subst y
    have hq3 := pow_ne_zero 3 hq
    simp [hq3,Ne.symm hq3]
  · have he : ∀ d : K, y^2+d*y=q^3 ↔ d=(q^3+y^2)/y := by
      intro d
      rw [eq_div_iff hy]
      constructor
      · intro h
        linear_combination h-y^2*(two_zero_counts (K:=K))
      · intro h
        linear_combination h+y^2*(two_zero_counts (K:=K))
    simp [he,hy]

theorem sum_cubic_root_cards (q : K) :
    (∑ d : K, (cubicRoots q d).card)=Fintype.card K := by
  classical
  simpa [cubicRoots] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset K) (Finset.univ : Finset K) (fun t => t^3+q*t))

theorem sum_cube_root_cards_nonzero :
    (∑ y ∈ (Finset.univ.filter (fun y : K => y ≠ 0)), (cubeRoots y).card)=
      (Finset.univ.filter (fun y : K => y ≠ 0)).card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset K)
    (Finset.univ.filter (fun y : K => y ≠ 0)) (fun a => a^3)
  simpa [cubeRoots] using h

/-- Pointwise root-count inequality, with equality automatic on the
split fibres and the only possible deficit on nonsplit fibres. -/
theorem cubic_filter_le (ω q d : K) (hω : ω^2+ω+1=0) (hq : q ≠ 0) :
    2*(cubicRoots q d).card+(quadraticRoots d (q^3)).card ≤
      2+∑ y ∈ quadraticRoots d (q^3), (cubeRoots y).card := by
  classical
  by_cases hd : d=0
  · subst d
    obtain ⟨r,hr⟩ := square_surjective_charTwo q
    have hr0 : r ≠ 0 := by
      intro he
      apply hq
      simpa [he] using hr.symm
    rw [cubicRoots_zero_card q r hq hr,resolvent_zero_set q r hr]
    simp [cubeRoots_card_three ω r hω hr0]
  · by_cases hs : ∃ y : K, y^2+d*y=q^3
    · have hcard : (quadraticRoots d (q^3)).card=2 := by
        rw [quadraticRoots_card d (q^3) hd,if_pos hs]
      have hsum : (∑ y ∈ quadraticRoots d (q^3), (cubeRoots y).card)=
          2*(cubicRoots q d).card := by
        calc
          _ = ∑ _y ∈ quadraticRoots d (q^3), (cubicRoots q d).card := by
            apply Finset.sum_congr rfl
            intro y hy
            exact (split_cubic_root_card q d y hq hd
              ((mem_quadraticRoots _ _ _).mp hy)).symm
          _ = _ := by simp [hcard]
      rw [hcard,hsum]
      omega
    · have hempty : quadraticRoots d (q^3)=∅ := by
        ext y
        simp only [mem_quadraticRoots,Finset.notMem_empty,iff_false]
        exact fun hy => hs ⟨y,hy⟩
      have hle := nonsplit_cubic_card_le_one ω q d hω hs
      rw [hempty]
      simp only [Finset.card_empty,add_zero,Finset.sum_empty]
      omega

/-- The summed inequalities have equal totals. Therefore equality
holds on every single parameter, including all nonsplit fibres.
No extension field or norm-torus theorem is needed. -/
theorem cubic_filter_count (ω q d : K) (hω : ω^2+ω+1=0) (hq : q ≠ 0) :
    2*(cubicRoots q d).card+(quadraticRoots d (q^3)).card =
      2+∑ y ∈ quadraticRoots d (q^3), (cubeRoots y).card := by
  classical
  have hQ : (∑ t : K, (quadraticRoots t (q^3)).card)=
      (Finset.univ.filter (fun y : K => y ≠ 0)).card := by
    simpa using sum_resolvent_weights q hq (fun _ => 1)
  have hR : (∑ t : K, ∑ y ∈ quadraticRoots t (q^3), (cubeRoots y).card)=
      (Finset.univ.filter (fun y : K => y ≠ 0)).card :=
    (sum_resolvent_weights q hq (fun y => (cubeRoots y).card)).trans
      sum_cube_root_cards_nonzero
  let L : K → ℕ := fun t => 2*(cubicRoots q t).card+(quadraticRoots t (q^3)).card
  let R : K → ℕ := fun t => 2+∑ y ∈ quadraticRoots t (q^3), (cubeRoots y).card
  have hsum : (∑ t : K, L t)=∑ t : K, R t := by
    dsimp [L,R]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      sum_cubic_root_cards,hQ,hR]
    simp [Nat.mul_comm]
  have hle : ∀ t : K, L t ≤ R t := fun t => cubic_filter_le ω q t hω hq
  apply le_antisymm (hle d)
  by_contra hn
  have hlt : L d < R d := by omega
  have hbad : (∑ t : K, L t)<∑ t : K, R t :=
    Finset.sum_lt_sum (fun t _ => hle t) ⟨d,Finset.mem_univ _,hlt⟩
  rw [hsum] at hbad
  exact (lt_irrefl _) hbad

theorem nonsplit_cubic_card_one (ω q d : K)
    (hω : ω^2+ω+1=0) (hq : q ≠ 0)
    (hn : ¬ ∃ y : K, y^2+d*y=q^3) :
    (cubicRoots q d).card=1 := by
  have he := cubic_filter_count ω q d hω hq
  have hempty : quadraticRoots d (q^3)=∅ := by
    ext y
    simp only [mem_quadraticRoots,Finset.notMem_empty,iff_false]
    exact fun hy => hn ⟨y,hy⟩
  rw [hempty] at he
  simp only [Finset.card_empty,add_zero,Finset.sum_empty] at he
  omega

end CubicCounts
end ApnRigidity
