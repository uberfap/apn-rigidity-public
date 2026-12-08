import ApnRigidity.OriginCount

open scoped BigOperators Classical

namespace ApnRigidity

section HorizontalCount
variable {L : Type*} [Field L] [CharP L 2] [Fintype L]

/-- At input coordinate a, the third input is a+x+y. We retain
the repeated-input solutions at a=0, where they are counted exactly. -/
noncomputable def horizontalPairs (s : ℕ) (a : L) : Finset (L × L) :=
  ((Finset.univ : Finset L).product Finset.univ).filter
    (fun p => dobbertin s p.1+dobbertin s p.2+dobbertin s (a+p.1+p.2)=0)

noncomputable def horizontalAxisTriples (s : ℕ) : Finset (Finset L) :=
  (Finset.univ : Finset L).powerset.filter (fun S =>
    S.card=3 ∧ (∑ x ∈ S,x)=1 ∧ (∑ x ∈ S,dobbertin s x)=0)

theorem mem_horizontalPairs (s : ℕ) (a : L) (p : L × L) :
    p∈horizontalPairs s a ↔
      dobbertin s p.1+dobbertin s p.2+dobbertin s (a+p.1+p.2)=0 := by
  classical
  simp [horizontalPairs]

theorem mem_horizontalAxisTriples (s : ℕ) (S : Finset L) :
    S∈horizontalAxisTriples s ↔ S.card=3 ∧
      (∑ x ∈ S,x)=1 ∧ (∑ x ∈ S,dobbertin s x)=0 := by
  classical
  simp [horizontalAxisTriples,Finset.subset_univ]

theorem horizontalPairs_scale (s : ℕ) (a : L) (ha : a≠0) :
    (horizontalPairs s a).card=(horizontalPairs s (1 : L)).card := by
  classical
  symm
  apply Finset.card_bij (fun p _ => (a*p.1,a*p.2))
  · intro p hp
    apply (mem_horizontalPairs s a _).mpr
    have hh := (mem_horizontalPairs s 1 p).mp hp
    change dobbertin s (a*p.1)+dobbertin s (a*p.2)+
      dobbertin s (a+a*p.1+a*p.2)=0
    rw [show a+a*p.1+a*p.2=a*(1+p.1+p.2) by ring,
      dobbertin_mul,dobbertin_mul,dobbertin_mul,← mul_add,← mul_add,hh,mul_zero]
  · intro p _ q _ h
    apply Prod.ext
    · exact mul_left_cancel₀ ha (congrArg Prod.fst h)
    · exact mul_left_cancel₀ ha (congrArg Prod.snd h)
  · intro p hp
    let x := p.1/a
    let y := p.2/a
    have hx : a*x=p.1 := by dsimp [x]; rw [mul_comm,div_mul_cancel₀ _ ha]
    have hy : a*y=p.2 := by dsimp [y]; rw [mul_comm,div_mul_cancel₀ _ ha]
    refine ⟨(x,y),(mem_horizontalPairs s 1 _).mpr ?_,Prod.ext hx hy⟩
    change dobbertin s x+dobbertin s y+dobbertin s (1+x+y)=0
    have hh := (mem_horizontalPairs s a p).mp hp
    have hF : dobbertin s a≠0 := by unfold dobbertin; exact pow_ne_zero _ ha
    apply mul_left_cancel₀ hF
    rw [mul_zero,mul_add,mul_add,← dobbertin_mul,← dobbertin_mul,← dobbertin_mul,
      hx,hy,show a*(1+x+y)=a+p.1+p.2 by rw [mul_add,mul_add,mul_one,hx,hy]]
    exact hh

theorem horizontalPairs_zero_iff (j : ℕ)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L)) (x y : L) :
    (x,y)∈horizontalPairs (4^j) 0 ↔ x=0 ∨ y=0 ∨ x=y := by
  have hF0 : dobbertin (4^j) (0 : L)=0 := dobbertin_zero_of_parameter j
  rw [mem_horizontalPairs]
  simp only [Prod.fst,Prod.snd,zero_add]
  constructor
  · intro h
    by_cases hx : x=0
    · exact Or.inl hx
    · right
      let u := y/x
      have hy : x*u=y := by dsimp [u]; rw [mul_comm,div_mul_cancel₀ _ hx]
      have hF : dobbertin (4^j) x≠0 := by unfold dobbertin; exact pow_ne_zero _ hx
      have hh : dobbertin (4^j) x*axisDelta (4^j) u=0 := by
        unfold axisDelta
        rw [mul_add,mul_add,mul_one,← dobbertin_mul,← dobbertin_mul,hy,
          show x*(u+1)=x+y by rw [mul_add,hy,mul_one,add_comm]]
        exact h
      have hu := axisDelta_eq_zero_of_APN j hAPN u ((mul_eq_zero.mp hh).resolve_left hF)
      rcases hu with hu | hu
      · left
        rw [← hy,hu,mul_zero]
      · right
        rw [← hy,hu,mul_one]
  · rintro (rfl | rfl | rfl) <;> simp [hF0,add_self_charTwo]

theorem horizontalPairs_zero_card (j : ℕ)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L)) :
    ((horizontalPairs (4^j) (0 : L)).card : ℂ)=3*(Fintype.card L : ℂ)-2 := by
  classical
  let f : L → L → ℂ := fun x y => if x=0 ∨ y=0 ∨ x=y then 1 else 0
  have he : ((horizontalPairs (4^j) (0 : L)).card : ℂ)=∑ x : L,∑ y : L,f x y := by
    calc
      _=∑ p ∈ horizontalPairs (4^j) (0 : L),(1 : ℂ) := by simp
      _=∑ p ∈ (Finset.univ : Finset (L × L)), if p∈horizontalPairs (4^j) 0 then 1 else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext p
        simp
      _=_ := by
        simp_rw [horizontalPairs_zero_iff j hAPN]
        exact Fintype.sum_prod_type _
  rw [he]
  have hrow (x : L) : (∑ y : L,f x y)=if x=0 then (Fintype.card L : ℂ) else 2 := by
    by_cases hx : x=0
    · simp [f,hx]
    · rw [if_neg hx]
      have hp (y : L) : f x y=(if y=0 then 1 else 0)+(if y=x then 1 else 0) := by
        by_cases hy : y=0
        · subst y
          simp [f,hx,Ne.symm hx]
        · by_cases hyx : y=x
          · subst y
            simp [f,hx]
          · simp [f,hx,hy,hyx,Ne.symm hyx]
      simp_rw [hp,Finset.sum_add_distrib]
      norm_num
  simp_rw [hrow]
  have hp (x : L) : (if x=0 then (Fintype.card L : ℂ) else 2)=
      2+(if x=0 then (Fintype.card L : ℂ)-2 else 0) := by
    by_cases hx : x=0 <;> simp [hx]
    <;> ring
  simp_rw [hp,Finset.sum_add_distrib]
  simp
  <;> ring

/-- All input triples with zero output sum, including repeated
inputs, can be counted either by input sum or by additive Fourier
inversion of the output multiset. -/
theorem horizontalPairs_fourier (s : ℕ) (ψ : L → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1) :
    (Fintype.card L : ℂ)*(∑ a : L, ((horizontalPairs s a).card : ℂ))=
      ∑ t : L, (∑ x : L,ψ (t*dobbertin s x))^3 := by
  classical
  let Q : ℂ := Fintype.card L
  let F : L → L := dobbertin s
  have hcount (a : L) : ((horizontalPairs s a).card : ℂ)=
      ∑ x : L,∑ y : L,if F x+F y+F (a+x+y)=0 then 1 else 0 := by
    calc
      _=∑ p ∈ horizontalPairs s a,(1 : ℂ) := by simp
      _=∑ p : L × L,if p∈horizontalPairs s a then 1 else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext p
        simp
      _=_ := by
        simp_rw [mem_horizontalPairs]
        exact Fintype.sum_prod_type _
  simp_rw [hcount]
  have hswap : (∑ a : L,∑ x : L,∑ y : L,
        if F x+F y+F (a+x+y)=0 then (1 : ℂ) else 0)=
      ∑ x : L,∑ y : L,∑ z : L,
        if F x+F y+F z=0 then (1 : ℂ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have h := Equiv.sum_comp (translationEquivOC (x+y))
      (fun z : L => if F x+F y+F z=0 then (1 : ℂ) else 0)
    simpa only [add_assoc] using h
  rw [hswap]
  simp only [Finset.mul_sum]
  have hrow (x y z : L) : (Fintype.card L : ℂ)*(if F x+F y+F z=0 then (1 : ℂ) else 0)=
      ∑ t : L,ψ (t*(F x+F y+F z)) := by
    rw [additive_sum_diagonal ψ hzero hadd hn]
    by_cases h : F x+F y+F z=0 <;> simp [h,Q]
  simp_rw [hrow]
  calc
    _=∑ x : L,∑ y : L,∑ t : L,∑ z : L,
        ψ (t*(F x+F y+F z)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _=∑ x : L,∑ t : L,∑ y : L,∑ z : L,
        ψ (t*(F x+F y+F z)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _=∑ t : L,∑ x : L,∑ y : L,∑ z : L,
        ψ (t*(F x+F y+F z)) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro t _
      simp_rw [mul_add,hadd]
      rw [pow_succ,pow_two]
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring

theorem horizontalPairs_fourier_value (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    (Fintype.card L : ℂ)*(∑ a : L,((horizontalPairs (4^j) a).card : ℂ))=
      (Fintype.card L : ℂ)^3+
        2*((Fintype.card L : ℂ)-1)*(gaussSumK χ ψ)^3 := by
  classical
  let Q : ℂ := Fintype.card L
  let g := gaussSumK χ ψ
  rw [horizontalPairs_fourier (4^j) ψ hzero hadd hψn]
  have hp (t : L) : (∑ x : L,ψ (t*dobbertin (4^j) x))^3=
      (if t=0 then Q^3 else 0)+g^3*((if t=0 then 0 else 2)+3*χ t+3*(χ t)^2) := by
    by_cases ht : t=0
    · simp [ht,hχ0,hzero,Q]
    · rw [dobbertin_power_sum ψ _ (dobbertinCubeFibres_of_card j hj hcard) t,
        gold_zero_linear χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn ω t hω ht,
        if_neg ht,if_neg ht,zero_add]
      have h3 := character_value_cube χ hmul hcube t ht
      change (g*(χ t+(χ t)^2))^3=g^3*(2+3*χ t+3*(χ t)^2)
      linear_combination g^3*((χ t)^3+3*(χ t)^2+3*χ t+2)*h3
  simp_rw [hp]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  obtain ⟨c,hc,hnc⟩ := hn
  have hsum : (∑ t : L, if t=0 then (0 : ℂ) else 2)=2*(Q-1) := by
    have he (t : L) : (if t=0 then (0 : ℂ) else 2)=2-(if t=0 then 2 else 0) := by
      by_cases h : t=0 <;> simp [h]
    simp_rw [he,Finset.sum_sub_distrib]
    simp [Q]
    <;> ring
  have hinner : (∑ t : L, ((if t=0 then (0 : ℂ) else 2)+3*χ t+3*(χ t)^2))=2*(Q-1) := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      multiplicative_sum_zero χ hmul c hc hnc,
      cubic_character_square_sum_zero χ hmul hcube c hc hnc,hsum]
    ring
  rw [hinner]
  simp [Q,g]
  <;> ring

/-- The nonzero horizontal fibre count follows without the signed
Walsh theorem, using only the APN property and the cube multiset. -/
theorem horizontalPairs_one_count (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    ((horizontalPairs (4^j) (1 : L)).card : ℂ)=
      (Fintype.card L : ℂ)-2+2*gaussSumK χ ψ := by
  classical
  let Q : ℂ := Fintype.card L
  let g := gaussSumK χ ψ
  let C : ℂ := (horizontalPairs (4^j) (1 : L)).card
  have hQ : Q≠0 := by
    change (Fintype.card L : ℂ)≠0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card L≠0)
  have hQ1 : Q-1≠0 := by
    intro h
    have h' : Q=1 := sub_eq_zero.mp h
    change (Fintype.card L : ℂ)=1 at h'
    have hc : Fintype.card L=1 := by exact_mod_cast h'
    have hlt : 1<Fintype.card L := Fintype.one_lt_card
    omega
  have hrow (a : L) : ((horizontalPairs (4^j) a).card : ℂ)=
      if a=0 then 3*Q-2 else C := by
    by_cases ha : a=0
    · subst a
      rw [if_pos rfl,horizontalPairs_zero_card j hAPN]
    · rw [if_neg ha,horizontalPairs_scale _ a ha]
  have he := horizontalPairs_fourier_value χ ψ j hj hcard hχ0 hmul hcube hn
    hzero hadd hsquare hψn ω hω
  simp_rw [hrow] at he
  have hsum : (∑ a : L, if a=0 then 3*Q-2 else C)=3*Q-2+(Q-1)*C := by
    have hp (a : L) : (if a=0 then 3*Q-2 else C)=
        C+(if a=0 then 3*Q-2-C else 0) := by
      by_cases h : a=0 <;> simp [h] <;> ring
    simp_rw [hp,Finset.sum_add_distrib]
    simp [Q]
    <;> ring
  rw [hsum] at he
  have hg := gaussSum_square_card χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn
  change g^2=Q at hg
  change Q*(3*Q-2+(Q-1)*C)=Q^3+2*(Q-1)*g^3 at he
  change C=Q-2+2*g
  apply mul_left_cancel₀ (mul_ne_zero hQ hQ1)
  linear_combination he+2*(Q-1)*g*hg

noncomputable def horizontalPairTriple (p : L × L) : Finset L :=
  {p.1,p.2,1+p.1+p.2}

theorem horizontalPair_distinct (s : ℕ) (x y : L)
    (h : (x,y)∈horizontalPairs s 1) :
    x≠y ∧ x≠1+x+y ∧ y≠1+x+y := by
  have he := (mem_horizontalPairs s 1 (x,y)).mp h
  change dobbertin s x+dobbertin s y+dobbertin s (1+x+y)=0 at he
  have hF1 : dobbertin s (1 : L)=1 := by simp [dobbertin]
  refine ⟨?_,?_,?_⟩
  · intro hxy
    subst y
    rw [add_self_charTwo,zero_add,add_assoc,add_self_charTwo,add_zero,hF1] at he
    exact one_ne_zero he
  · intro hxy
    have hy : y=1 := by
      have hh : x=(1+x)+y := hxy
      have hz := congrArg (fun z : L => z+x) hh
      change x+x=(1+x+y)+x at hz
      have hr : (1+x+y)+x=1+y := by
        calc
          _=(1+y)+(x+x) := by ring
          _=_ := by rw [add_self_charTwo,add_zero]
      rw [add_self_charTwo,hr] at hz
      by_contra hne
      exact add_ne_zero_of_ne_charTwo (Ne.symm hne) hz.symm
    rw [← hxy,hy,hF1] at he
    have hh : dobbertin s x+1+dobbertin s x=1 := by
      calc
        _=1+(dobbertin s x+dobbertin s x) := by ring
        _=_ := by rw [add_self_charTwo,add_zero]
    rw [hh] at he
    exact one_ne_zero he
  · intro hxy
    have hx : x=1 := by
      have hz := congrArg (fun z : L => z+y) hxy
      change y+y=(1+x+y)+y at hz
      rw [add_self_charTwo,add_assoc (1+x) y y,add_self_charTwo,add_zero] at hz
      by_contra hne
      exact add_ne_zero_of_ne_charTwo (Ne.symm hne) hz.symm
    rw [← hxy,hx,hF1,add_assoc,add_self_charTwo,add_zero] at he
    exact one_ne_zero he

theorem horizontalPairTriple_maps (s : ℕ) (p : L × L)
    (hp : p∈horizontalPairs s 1) :
    horizontalPairTriple p∈horizontalAxisTriples s := by
  classical
  obtain ⟨x,y⟩ := p
  obtain ⟨hxy,hxz,hyz⟩ := horizontalPair_distinct s x y hp
  apply (mem_horizontalAxisTriples s _).mpr
  change ({x,y,1+x+y} : Finset L).card=3 ∧
    (∑ u ∈ ({x,y,1+x+y} : Finset L),u)=1 ∧
    (∑ u ∈ ({x,y,1+x+y} : Finset L),dobbertin s u)=0
  refine ⟨triple_set_card x y (1+x+y) hxy hxz hyz,?_,?_⟩
  · change (∑ u ∈ ({x,y,1+x+y} : Finset L),id u)=1
    rw [triple_set_sum id x y (1+x+y) hxy hxz hyz]
    change x+y+(1+x+y)=1
    calc
      _=1+((x+y)+(x+y)) := by ring
      _=_ := by rw [add_self_charTwo,add_zero]
  · rw [triple_set_sum (dobbertin s) x y (1+x+y) hxy hxz hyz]
    exact (mem_horizontalPairs s 1 (x,y)).mp hp

/-- Recover any three-element input set with sum one from two
distinct members. The third member is exactly 1+x+y. -/
theorem triple_one_sum_recover (S : Finset L) (hc : S.card=3)
    (hs : (∑ u ∈ S,u)=1) (x y : L) (hx : x∈S) (hy : y∈S) (hxy : x≠y) :
    horizontalPairTriple (x,y)=S ∧ x≠1+x+y ∧ y≠1+x+y := by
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
  change (∑ u ∈ ({x,y,z} : Finset L),id u)=1 at hs
  rw [triple_set_sum id x y z hxy hzx.symm hzy.symm] at hs
  change x+y+z=1 at hs
  have hz' : 1+x+y=z := by
    have hh := congrArg (fun t : L => t+(x+y)) hs
    change (x+y+z)+(x+y)=1+(x+y) at hh
    have hr : (x+y+z)+(x+y)=z := by
      calc
        _=z+((x+y)+(x+y)) := by ring
        _=_ := by rw [add_self_charTwo,add_zero]
    rw [hr] at hh
    simpa only [add_assoc] using hh.symm
  unfold horizontalPairTriple
  simp only [Prod.fst,Prod.snd,hz']
  exact ⟨hset,hzx.symm,hzy.symm⟩

theorem horizontalPairTriple_fiber (s : ℕ) (S : Finset L)
    (hS : S∈horizontalAxisTriples s) :
    (horizontalPairs s 1).filter (fun p => horizontalPairTriple p=S)=S.offDiag := by
  classical
  obtain ⟨hc,hs,hF⟩ := (mem_horizontalAxisTriples s S).mp hS
  ext p
  obtain ⟨x,y⟩ := p
  simp only [Finset.mem_filter,Finset.mem_offDiag]
  constructor
  · rintro ⟨he,hset⟩
    obtain ⟨hxy,_,_⟩ := horizontalPair_distinct s x y he
    refine ⟨?_,?_,hxy⟩
    · rw [← hset]
      simp [horizontalPairTriple]
    · rw [← hset]
      simp [horizontalPairTriple]
  · rintro ⟨hx,hy,hxy⟩
    obtain ⟨hset,hxz,hyz⟩ := triple_one_sum_recover S hc hs x y hx hy hxy
    refine ⟨(mem_horizontalPairs s 1 _).mpr ?_,hset⟩
    rw [← hset] at hF
    change (∑ u ∈ ({x,y,1+x+y} : Finset L),dobbertin s u)=0 at hF
    rw [triple_set_sum (dobbertin s) x y (1+x+y) hxy hxz hyz] at hF
    exact hF

theorem horizontalPairs_sixfold (s : ℕ) :
    (horizontalPairs s (1 : L)).card=6*(horizontalAxisTriples (L:=L) s).card := by
  classical
  have he := Finset.card_eq_sum_card_fiberwise
    (f:=horizontalPairTriple) (s:=horizontalPairs s (1 : L)) (t:=horizontalAxisTriples s)
    (fun p hp => horizontalPairTriple_maps s p hp)
  rw [he]
  have hpoint : ∀ S∈horizontalAxisTriples (L:=L) s,
      ((horizontalPairs s 1).filter (fun p => horizontalPairTriple p=S)).card=6 := by
    intro S hS
    rw [horizontalPairTriple_fiber s S hS,Finset.offDiag_card,
      ((mem_horizontalAxisTriples s S).mp hS).1]
  rw [Finset.sum_congr rfl hpoint,Finset.sum_const]
  simp [Nat.mul_comm]

theorem horizontalAxisMultiplicity_of_APN (χ ψ : L → ℂ) (j : ℕ)
    (hj : j≠0) (hcard : Fintype.card L=(4^j)^5)
    (hAPN : IsAPNMap (dobbertin (4^j) : L → L))
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : L, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (ω : L) (hω : ω^2+ω+1=0) :
    6*((horizontalAxisTriples (L:=L) (4^j)).card : ℂ)=
      ((4 : ℂ)^j)^5-2+2*(4 : ℂ)^(2*j)*gaussSign j := by
  have he := horizontalPairs_one_count χ ψ j hj hcard hAPN hχ0 hmul hcube hn
    hzero hadd hsquare hψn ω hω
  rw [horizontalPairs_sixfold,Nat.cast_mul,hcard,Nat.cast_pow,Nat.cast_pow,
    gaussSum_quintic_sign χ ψ j hcard hχ0 hmul hcube hn hzero hadd hsquare hψn] at he
  linear_combination he

end HorizontalCount
end ApnRigidity
