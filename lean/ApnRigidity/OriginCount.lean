import ApnRigidity.AxisInputs
import ApnRigidity.CorrelationExpansion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open scoped BigOperators Classical

namespace ApnRigidity

section OriginCount
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

def originPairEquation (s : ℕ) (x y : L) : Prop :=
  dobbertin s x+dobbertin s y+dobbertin s (x+y)=1

/-- Two ordered coordinates determine the third coordinate uniquely. -/
noncomputable def originOrderedPairs (s : ℕ) : Finset (L × L) :=
  ((Finset.univ : Finset L).product Finset.univ).filter
    (fun p => originPairEquation s p.1 p.2)

/-- The actual unordered three-element input sets whose graph-point
sum is (0,1). This is the exclude multiplicity of the origin axis. -/
noncomputable def originAxisTriples (s : ℕ) : Finset (Finset L) :=
  (Finset.univ : Finset L).powerset.filter (fun S =>
    S.card=3 ∧ (∑ x ∈ S,x)=0 ∧ (∑ x ∈ S,dobbertin s x)=1)

theorem mem_originOrderedPairs (s : ℕ) (p : L × L) :
    p∈originOrderedPairs s ↔ originPairEquation s p.1 p.2 := by
  classical
  simp [originOrderedPairs]

theorem mem_originAxisTriples (s : ℕ) (S : Finset L) :
    S∈originAxisTriples s ↔
      S.card=3 ∧ (∑ x ∈ S,x)=0 ∧ (∑ x ∈ S,dobbertin s x)=1 := by
  classical
  simp [originAxisTriples,Finset.subset_univ]

/-- Every solution lies away from the zero and diagonal rows. -/
theorem originPair_distinct (s : ℕ) (hF0 : dobbertin s (0 : L)=0)
    (x y : L) (h : originPairEquation s x y) :
    x≠0 ∧ y≠0 ∧ x≠y := by
  unfold originPairEquation at h
  refine ⟨?_,?_,?_⟩
  · intro hx
    subst x
    simp [hF0,add_self_charTwo] at h
  · intro hy
    subst y
    simp [hF0,add_self_charTwo] at h
  · intro he
    subst y
    simp [hF0,add_self_charTwo] at h

theorem originOrderedPairs_normalize (s : ℕ) (hF0 : dobbertin s (0 : L)=0) :
    ((originOrderedPairs (L:=L) s).card : ℂ)=
      ∑ u : L, ∑ x ∈ Finset.univ.filter (fun x : L => x≠0),
        if dobbertin s x*axisDelta s u=1 then (1 : ℂ) else 0 := by
  classical
  let f : L → L → ℂ := fun x y => if originPairEquation s x y then 1 else 0
  have he : ((originOrderedPairs (L:=L) s).card : ℂ)=∑ x : L, ∑ y : L, f x y := by
    calc
      _=∑ p ∈ originOrderedPairs (L:=L) s, (1 : ℂ) := by simp
      _=_ := by
        unfold originOrderedPairs
        rw [Finset.sum_filter]
        exact Finset.sum_product _ _ _
  have h0 : (∑ y : L, f 0 y)=0 := by
    apply Finset.sum_eq_zero
    intro y _
    have h : ¬originPairEquation s 0 y := fun hh =>
      (originPair_distinct s hF0 0 y hh).1 rfl
    simp [f,h]
  rw [he]
  have hcut := nonzero_sum_complete (fun x : L => ∑ y : L, f x y)
  rw [h0,sub_zero] at hcut
  rw [← hcut]
  have hscale : (∑ x ∈ Finset.univ.filter (fun x : L => x≠0), ∑ y : L, f x y)=
      ∑ x ∈ Finset.univ.filter (fun x : L => x≠0), ∑ u : L,
        if dobbertin s x*axisDelta s u=1 then (1 : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    calc
      _=∑ u : L, f x (x*u) := (Equiv.sum_comp (scaleEquivGC x hx0) (f x)).symm
      _=_ := by
        apply Finset.sum_congr rfl
        intro u _
        unfold f originPairEquation
        rw [show x+x*u=x*(u+1) by ring,dobbertin_mul s x u,dobbertin_mul s x (u+1)]
        have hh : dobbertin s x+dobbertin s x*dobbertin s u+
            dobbertin s x*dobbertin s (u+1)=dobbertin s x*axisDelta s u := by
          unfold axisDelta
          ring
        rw [hh]
  rw [hscale,Finset.sum_comm]

/-- Exact ordered-pair count from the original character sum.
The zero-delta rows are removed by APN, while each nonzero row
uses the actual Dobbertin power-map fibre count. -/
theorem originOrderedPairs_character_count (χ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : L, c≠0 ∧ χ c≠1) (ω : L) (hω : ω^2+ω+1=0) :
    ((originOrderedPairs (L:=L) (4^j)).card : ℂ)=
      (Fintype.card L : ℂ)-2+2*axisTrace (4^j) χ := by
  classical
  let s := 4^j
  have hF0 : dobbertin s (0 : L)=0 := dobbertin_zero_of_parameter j
  rw [originOrderedPairs_normalize s hF0]
  have hrow (u : L) :
      (∑ x ∈ Finset.univ.filter (fun x : L => x≠0),
        if dobbertin s x*axisDelta s u=1 then (1 : ℂ) else 0)=
        (if axisDelta s u=0 then (0 : ℂ) else 1)+χ (axisDelta s u)+(χ (axisDelta s u))^2 := by
    let a := axisDelta s u
    by_cases ha : a=0
    · simp [a,ha,hχ0]
    · have hset : (Finset.univ.filter (fun x : L => x≠0)).filter
          (fun x => dobbertin s x*a=1)=
          Finset.univ.filter (fun x : L => dobbertin s x=1/a) := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨_,hx⟩
          exact (eq_div_iff ha).mpr hx
        · intro hx
          refine ⟨?_,(eq_div_iff ha).mp hx⟩
          intro hx0
          rw [hx0,hF0] at hx
          exact (div_ne_zero one_ne_zero ha) hx.symm
      change (∑ x ∈ Finset.univ.filter (fun x : L => x≠0),
        if dobbertin s x*a=1 then (1 : ℂ) else 0)=_
      rw [← Finset.sum_filter,hset,Finset.sum_const,nsmul_eq_mul,mul_one]
      have h := dobbertinCubeFibres_of_card (L:=L) j hj hcard (1/a)
      change (Finset.univ.filter (fun x : L => dobbertin s x=1/a)).card=
        (cubeRoots (1/a)).card at h
      rw [h,cube_root_character_count χ hχ0 hmul hcube hn ω (1/a) hω,
        cubic_character_div χ hχ0 hmul hcube,cubic_character_one χ hcube,one_mul]
      change 1+(χ a)^2+((χ a)^2)^2=(if a=0 then 0 else 1)+χ a+(χ a)^2
      rw [if_neg ha,← pow_mul,character_four_eq χ hχ0 hmul hcube]
      ring
  simp_rw [hrow,Finset.sum_add_distrib]
  have hzeroIff (u : L) : axisDelta s u=0 ↔ u=0 ∨ u=1 := by
    constructor
    · exact axisDelta_eq_zero_of_APN j hAPN u
    · rintro (rfl | rfl)
      · exact (axisDelta_zero_one s hF0).1
      · exact (axisDelta_zero_one s hF0).2
  have hones : (∑ u : L, if axisDelta s u=0 then (0 : ℂ) else 1)=
      (Fintype.card L : ℂ)-2 := by
    simp_rw [hzeroIff]
    have hpoint : ∀ u : L, (if u=0 ∨ u=1 then (0 : ℂ) else 1)=
        1-(if u=0 then 1 else 0)-(if u=1 then 1 else 0) := by
      intro u
      by_cases h0 : u=0
      · subst u
        simp
      · by_cases h1 : u=1 <;> simp [h0,h1]
    simp_rw [hpoint,Finset.sum_sub_distrib]
    simp
    <;> ring
  rw [hones,axisTrace_square_character χ hmul s]
  have htrace : (∑ u : L, χ (axisDelta s u))=axisTrace s χ := rfl
  rw [htrace]
  ring

noncomputable def originPairTriple (p : L × L) : Finset L :=
  {p.1,p.2,p.1+p.2}

theorem triple_set_card (x y z : L) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ({x,y,z} : Finset L).card=3 := by
  classical
  simp [hxy,hxz,hyz]

theorem triple_set_sum (f : L → L) (x y z : L) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (∑ u ∈ ({x,y,z} : Finset L), f u)=f x+f y+f z := by
  classical
  rw [Finset.sum_insert (by simp [hxy,hxz]),Finset.sum_insert (by simpa using hyz),
    Finset.sum_singleton]
  ring

theorem originPairTriple_maps (s : ℕ) (hF0 : dobbertin s (0 : L)=0)
    (p : L × L) (hp : p∈originOrderedPairs s) :
    originPairTriple p∈originAxisTriples s := by
  classical
  obtain ⟨x,y⟩ := p
  have he := (mem_originOrderedPairs s (x,y)).mp hp
  obtain ⟨hx0,hy0,hxy⟩ := originPair_distinct s hF0 x y he
  have hxz : x≠x+y := by
    intro h
    apply hy0
    exact (add_left_cancel ((add_zero x).trans h)).symm
  have hyz : y≠x+y := by
    intro h
    exact hx0 (add_right_cancel ((zero_add y).trans h)).symm
  apply (mem_originAxisTriples s _).mpr
  change ({x,y,x+y} : Finset L).card=3 ∧
    (∑ u ∈ ({x,y,x+y} : Finset L),u)=0 ∧
    (∑ u ∈ ({x,y,x+y} : Finset L),dobbertin s u)=1
  refine ⟨triple_set_card x y (x+y) hxy hxz hyz,?_,?_⟩
  · change (∑ u ∈ ({x,y,x+y} : Finset L), id u)=0
    rw [triple_set_sum id x y (x+y) hxy hxz hyz]
    exact add_self_charTwo (x+y)
  · rw [triple_set_sum (dobbertin s) x y (x+y) hxy hxz hyz]
    exact he

/-- Every three-element set of zero sum is recovered from any two
distinct members. This supplies all six orderings, not a division
by six asserted on the basis of an informal orbit argument. -/
theorem triple_zero_sum_recover (S : Finset L) (hc : S.card=3)
    (hs : (∑ u ∈ S,u)=0) (x y : L) (hx : x∈S) (hy : y∈S) (hxy : x≠y) :
    originPairTriple (x,y)=S := by
  classical
  have hex : ∃ z∈S, z≠x ∧ z≠y := by
    by_contra hn
    have hsub : S⊆({x,y} : Finset L) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra h
      exact hn ⟨z,hz,fun hz' => h (Or.inl hz'),fun hz' => h (Or.inr hz')⟩
    have hle := Finset.card_le_card hsub
    rw [hc,Finset.card_insert_of_notMem (by simpa using hxy),Finset.card_singleton] at hle
    omega
  obtain ⟨z,hz,hzx,hzy⟩ := hex
  have hsub : ({x,y,z} : Finset L)⊆S := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hset : ({x,y,z} : Finset L)=S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc,triple_set_card x y z hxy hzx.symm hzy.symm])
  rw [← hset] at hs
  change (∑ u ∈ ({x,y,z} : Finset L), id u)=0 at hs
  rw [triple_set_sum id x y z hxy hzx.symm hzy.symm] at hs
  have hz' : x+y=z := by
    by_contra hn
    exact add_ne_zero_of_ne_charTwo hn hs
  unfold originPairTriple
  rw [hz',hset]

theorem originPairTriple_fiber (s : ℕ) (hF0 : dobbertin s (0 : L)=0)
    (S : Finset L) (hS : S∈originAxisTriples s) :
    (originOrderedPairs s).filter (fun p => originPairTriple p=S)=S.offDiag := by
  classical
  obtain ⟨hc,hs,hF⟩ := (mem_originAxisTriples s S).mp hS
  ext p
  obtain ⟨x,y⟩ := p
  simp only [Finset.mem_filter,mem_originOrderedPairs,Finset.mem_offDiag]
  constructor
  · rintro ⟨he,hset⟩
    obtain ⟨_,_,hxy⟩ := originPair_distinct s hF0 x y he
    refine ⟨?_,?_,hxy⟩
    · rw [← hset]
      simp [originPairTriple]
    · rw [← hset]
      simp [originPairTriple]
  · rintro ⟨hx,hy,hxy⟩
    have hset := triple_zero_sum_recover S hc hs x y hx hy hxy
    have hxz : x≠x+y := by
      intro h
      have hy0 : y=0 := (add_left_cancel ((add_zero x).trans h)).symm
      -- A zero member makes the remaining two equal, contrary to card three.
      have hz := hset
      rw [hy0] at hz
      have hle : S.card≤2 := by
        rw [← hz]
        have hsub : originPairTriple (x,(0 : L))⊆({x,0} : Finset L) := by
          intro u hu
          simpa [originPairTriple,add_zero,or_comm] using hu
        have hh := Finset.card_le_card hsub
        have hh2 := Finset.card_insert_le x ({0} : Finset L)
        simp only [Finset.card_singleton] at hh2
        omega
      omega
    have hyz : y≠x+y := by
      intro h
      have hx0 : x=0 := (add_right_cancel ((zero_add y).trans h)).symm
      have hle : S.card≤2 := by
        rw [← hset,hx0]
        have hsub : originPairTriple ((0 : L),y)⊆({0,y} : Finset L) := by
          intro u hu
          simpa [originPairTriple,zero_add] using hu
        have hh := Finset.card_le_card hsub
        have hh2 := Finset.card_insert_le (0 : L) ({y} : Finset L)
        simp only [Finset.card_singleton] at hh2
        omega
      omega
    refine ⟨?_,hset⟩
    rw [← hset] at hF
    change (∑ u ∈ ({x,y,x+y} : Finset L),dobbertin s u)=1 at hF
    rw [triple_set_sum (dobbertin s) x y (x+y) hxy hxz hyz] at hF
    exact hF

theorem originOrderedPairs_sixfold (s : ℕ) (hF0 : dobbertin s (0 : L)=0) :
    (originOrderedPairs (L:=L) s).card=6*(originAxisTriples (L:=L) s).card := by
  classical
  have he := Finset.card_eq_sum_card_fiberwise
    (f:=originPairTriple) (s:=originOrderedPairs (L:=L) s) (t:=originAxisTriples s)
    (fun p hp => originPairTriple_maps s hF0 p hp)
  rw [he]
  have hpoint : ∀ S∈originAxisTriples (L:=L) s,
      ((originOrderedPairs s).filter (fun p => originPairTriple p=S)).card=6 := by
    intro S hS
    rw [originPairTriple_fiber s hF0 S hS,Finset.offDiag_card,
      ((mem_originAxisTriples s S).mp hS).1]
  rw [Finset.sum_congr rfl hpoint,Finset.sum_const]
  simp [Nat.mul_comm]

/-- Exact numerical exclude multiplicity, once the original trace
identity is certified. Stated without division to avoid truncation. -/
theorem originAxisTriples_of_trace (χ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : L, c≠0 ∧ χ c≠1) (ω : L) (hω : ω^2+ω+1=0)
    (htrace : axisTraceGoal j χ) :
    6*((originAxisTriples (L:=L) (4^j)).card : ℂ)=
      ((4 : ℂ)^j)^5-2+2*(4 : ℂ)^(2*j)*gaussSign j := by
  have he := originOrderedPairs_character_count χ j hj hcard hAPN hχ0 hmul hcube hn ω hω
  rw [originOrderedPairs_sixfold (4^j) (dobbertin_zero_of_parameter j),
    Nat.cast_mul,hcard,Nat.cast_pow,Nat.cast_pow] at he
  unfold axisTraceGoal at htrace
  rw [htrace] at he
  linear_combination he

end OriginCount
end ApnRigidity
