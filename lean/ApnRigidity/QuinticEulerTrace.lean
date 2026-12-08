import ApnRigidity.QuinticEulerRoots

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section EulerQuinticSplit
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def quinticIrredSet : Finset K[X] :=
  (monicDegreeSet 5).filter Irreducible

theorem mem_quinticIrredSet (p : K[X]) :
    p ∈ quinticIrredSet ↔ p.Monic ∧ p.natDegree=5 ∧ Irreducible p := by
  classical
  simp only [quinticIrredSet,Finset.mem_filter,mem_monicDegreeSet,and_assoc]

/-- At the prime degree five the only logarithmic terms are
linear factors to the fifth power and quintic irreducibles. -/
theorem monicLogCoeff_five_split (w : K[X] → ℂ) :
    monicLogCoeff w 5 5=
      (∑ p ∈ (monicDegreeSet 1 : Finset K[X]), w (p^5))+
      5*(∑ p ∈ (quinticIrredSet : Finset K[X]), w p) := by
  classical
  let I : Finset K[X] := monicIrredSet 5
  have hterm : ∀ p ∈ I,
      (∑ k ∈ Finset.range 5,
        if (k+1)*p.natDegree=5 then (p.natDegree : ℂ)*w (p^(k+1)) else 0)=
        (if p.natDegree=1 then w (p^5) else 0)+
        (if p.natDegree=5 then 5*w p else 0) := by
    intro p hp
    obtain ⟨_,hd,hi⟩ := (mem_monicIrredSet 5 p).mp hp
    have hpos := hi.natDegree_pos
    have hc : ∀ k ∈ Finset.range 5,
        (k+1)*p.natDegree=5 ↔ (k=4 ∧ p.natDegree=1) ∨ (k=0 ∧ p.natDegree=5) := by
      intro k hk
      have hk5 := Finset.mem_range.mp hk
      interval_cases k <;> omega
    by_cases h1 : p.natDegree=1
    · have h5 : p.natDegree≠5 := by omega
      rw [if_pos h1,if_neg h5,add_zero,Finset.sum_eq_single 4]
      · norm_num [h1]
      · intro k hk hne
        have hne' : (k+1)*p.natDegree≠5 := by
          intro h
          rcases (hc k hk).mp h with h | h
          · exact hne h.1
          · exact h5 h.2
        rw [if_neg hne']
      · simp
    · by_cases h5 : p.natDegree=5
      · rw [if_neg h1,if_pos h5,zero_add,Finset.sum_eq_single 0]
        · norm_num [h5]
        · intro k hk hne
          have hne' : (k+1)*p.natDegree≠5 := by
            intro h
            rcases (hc k hk).mp h with h | h
            · exact h1 h.2
            · exact hne h.1
          rw [if_neg hne']
        · simp
      · rw [if_neg h1,if_neg h5,add_zero]
        apply Finset.sum_eq_zero
        intro k hk
        have hne : (k+1)*p.natDegree≠5 := by
          intro h
          rcases (hc k hk).mp h with h | h
          · exact h1 h.2
          · exact h5 h.2
        rw [if_neg hne]
  have hsum : monicLogCoeff w 5 5=
      ∑ p ∈ I, ((if p.natDegree=1 then w (p^5) else 0)+
        (if p.natDegree=5 then 5*w p else 0)) := by
    unfold monicLogCoeff
    exact Finset.sum_congr rfl hterm
  rw [hsum,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
  have hS1 : I.filter (fun p => p.natDegree=1)=monicDegreeSet 1 := by
    ext p
    rw [Finset.mem_filter,mem_monicIrredSet,mem_monicDegreeSet]
    constructor
    · rintro ⟨⟨hm,_,_⟩,hd⟩
      exact ⟨hm,hd⟩
    · rintro ⟨hm,hd⟩
      have hdeg : p.degree=1 := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
        norm_num
      exact ⟨⟨hm,by omega,Polynomial.irreducible_of_degree_eq_one hdeg⟩,hd⟩
  have hS5 : I.filter (fun p => p.natDegree=5)=quinticIrredSet := by
    ext p
    rw [Finset.mem_filter,mem_monicIrredSet,mem_quinticIrredSet]
    constructor
    · rintro ⟨⟨hm,_,hi⟩,hd⟩
      exact ⟨hm,hd,hi⟩
    · rintro ⟨hm,hd,hi⟩
      exact ⟨⟨hm,hd.le,hi⟩,hd⟩
  rw [hS1,hS5,← Finset.mul_sum]

/-- The linear monic polynomial space is literally indexed by K. -/
theorem monicLinear_sum (f : K[X] → ℂ) :
    (∑ p ∈ (monicDegreeSet 1 : Finset K[X]), f p)=
      ∑ a : K, f (X+C a) := by
  classical
  symm
  apply Finset.sum_bij (fun a _ => X+C a)
  · intro a _
    exact (mem_monicDegreeSet 1 _).mpr ⟨monic_X_add_C a,natDegree_X_add_C a⟩
  · intro a _ b _ he
    have h := congrArg (fun p : K[X] => p.coeff 0) he
    simpa using h
  · intro p hp
    obtain ⟨hm,hd⟩ := (mem_monicDegreeSet 1 p).mp hp
    refine ⟨p.coeff 0,Finset.mem_univ _,?_⟩
    ext n
    rcases lt_trichotomy n 1 with h | h | h
    · have hn : n=0 := by omega
      simp [hn]
    · subst n
      have he := hm.coeff_natDegree
      rw [hd] at he
      simp [he]
    · have he := Polynomial.coeff_eq_zero_of_natDegree_lt (p:=p) (by omega : p.natDegree<n)
      rw [he,Polynomial.coeff_add]
      have h0 : n≠0 := by omega
      have h1 : n≠1 := by omega
      simp [Polynomial.coeff_X,Polynomial.coeff_C,h0,Ne.symm h1]
  · intros
    rfl

end EulerQuinticSplit

section QuinticTraceAssembly
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- Fixed points correspond to the fifth power of the actual
linear base polynomial. -/
theorem quinticBasePoly_fixed (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (a : K) :
    quinticBasePoly i j hj hK hL (i a)=(X+C a)^5 := by
  apply Polynomial.map_injective i i.injective
  rw [(quinticBasePoly_spec i j hj hK hL (i a)).2.2]
  have ha : (i a)^(4^j)=i a := by rw [← map_pow,← hK,FiniteField.pow_card]
  unfold quinticOrbitPoly
  rw [ha,fixed_pow_iterate _ 2 _ ha,fixed_pow_iterate _ 3 _ ha,
    fixed_pow_iterate _ 4 _ ha]
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  ring

/-- All nonfixed points map to quintic irreducibles, and the
actual fibres have size five. -/
theorem quinticBasePoly_nonfixed_sum (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (w : K[X] → ℂ) :
    (∑ z ∈ (Finset.univ : Finset L).filter (fun z => z^(4^j)≠z),
      w (quinticBasePoly i j hj hK hL z))=
      5*(∑ p ∈ (quinticIrredSet : Finset K[X]), w p) := by
  classical
  let S : Finset L := Finset.univ.filter (fun z => z^(4^j)≠z)
  let f : L → K[X] := quinticBasePoly i j hj hK hL
  let I : Finset K[X] := quinticIrredSet
  have hmap : ∀ z ∈ S, f z ∈ I := by
    intro z hz
    obtain ⟨hm,hd,_⟩ := quinticBasePoly_spec i j hj hK hL z
    exact (mem_quinticIrredSet _).mpr ⟨hm,hd,
      quinticBasePoly_nonfixed_irred i j hj hK hL z (Finset.mem_filter.mp hz).2⟩
  calc
    _ = ∑ p ∈ I, ∑ z ∈ S.filter (fun z => f z=p), w (f z) :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun z => w (f z))).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hm,hd,hi⟩ := (mem_quinticIrredSet p).mp hp
      have hset : S.filter (fun z => f z=p)=
          Finset.univ.filter (fun z : L => p.eval₂ i z=0) := by
        ext z
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,S]
        change (z^(4^j)≠z ∧ f z=p) ↔ _
        rw [quinticBasePoly_eq_iff_root i j hj hK hL p hm hi hd]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨quintic_irred_root_nonfixed i j hj hK p hm hi hd z h,h⟩
      have hconst : (∑ z ∈ S.filter (fun z => f z=p), w (f z))=
          ∑ _z ∈ S.filter (fun z => f z=p), w p := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      rw [hconst,hset,Finset.sum_const,nsmul_eq_mul,
        quintic_irred_root_card i j hj hK hL p hm hi hd]
      norm_num

/-- The exact finite extension trace equals the logarithmic
coefficient for every weight on the descended orbit polynomial.
This is the counting part of the degree-five Euler identity. -/
theorem quinticBasePoly_sum_logCoeff (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (w : K[X] → ℂ) :
    (∑ z : L, w (quinticBasePoly i j hj hK hL z))=monicLogCoeff w 5 5 := by
  classical
  let f : L → ℂ := fun z => w (quinticBasePoly i j hj hK hL z)
  have he : (∑ z : L, f z)=
      (∑ z ∈ (quinticFixedDomain j : Finset L), f z)+
      (∑ z ∈ (Finset.univ : Finset L).filter (fun z => z^(4^j)≠z), f z) := by
    unfold quinticFixedDomain
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z^(4^j)=z <;> simp [hz]
  change (∑ z : L,f z)=_
  rw [he,quinticFixed_sum_transport i j f hj hK]
  have hfixed : (∑ a : K, f (i a))=∑ a : K, w ((X+C a)^5) := by
    apply Finset.sum_congr rfl
    intro a _
    dsimp [f]
    rw [quinticBasePoly_fixed i j hj hK hL a]
  rw [hfixed]
  change _+(∑ z ∈ (Finset.univ : Finset L).filter (fun z => z^(4^j)≠z),
    w (quinticBasePoly i j hj hK hL z))=_
  rw [quinticBasePoly_nonfixed_sum i j hj hK hL w,monicLogCoeff_five_split,
    monicLinear_sum (fun p : K[X] => w (p^5))]

/-- The descended polynomial weight is exactly the actual
trace/norm/second-coefficient expression. -/
theorem quinticBasePoly_weight (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ψ ε η : L → ℂ) (d : K) (z : L) :
    eulerPolynomialWeight (fun x : K => ψ (i x)) (fun x : K => ε (i x))
      (fun x : K => η (i x)) d (quinticBasePoly i j hj hK hL z)=
      η (quinticN (4^j) z)*ε (quinticT (4^j) z)*
        ψ (quinticE2 (4^j) z+i d*quinticT (4^j) z) := by
  let p := quinticBasePoly i j hj hK hL z
  obtain ⟨hm,hd,hmap⟩ := quinticBasePoly_spec i j hj hK hL z
  change p.Monic at hm
  change p.natDegree=5 at hd
  change p.map i=quinticOrbitPoly (4^j) z at hmap
  have h0 : i (p.coeff 0)=quinticN (4^j) z := by
    rw [← Polynomial.coeff_map,hmap,quinticOrbitPoly_constant]
  have h1 : i (eulerCoeff1 p)=quinticT (4^j) z := by
    rw [eulerCoeff1_of_degree p 5 (by decide) hd,← Polynomial.coeff_map,hmap,
      ← eulerCoeff1_of_degree _ 5 (by decide) (quinticOrbitPoly_degree (4^j) z),
      quinticOrbitPoly_first]
  have h2 : i (eulerCoeff2 p)=quinticE2 (4^j) z := by
    rw [eulerCoeff2_of_degree p 5 (by decide) hd,← Polynomial.coeff_map,hmap,
      ← eulerCoeff2_of_degree _ 5 (by decide) (quinticOrbitPoly_degree (4^j) z),
      quinticOrbitPoly_second]
  change eulerPolynomialWeight (fun x : K => ψ (i x)) (fun x : K => ε (i x))
    (fun x : K => η (i x)) d p=_
  unfold eulerPolynomialWeight
  simp only [map_add,map_mul,h0,h1,h2]

/-- The exact degree-five extension-field Euler trace identity.
The only character premises are the restriction laws on K.
The trace, norm, second coefficient and extension sum are actual
finite-field expressions. -/
theorem quinticEuler_trace_five (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (ψ ε η : L → ℂ) (d : K)
    (hε : IsQuadraticRefinement (fun x : K => ψ (i x)) (fun x : K => ε (i x)))
    (hη : ∀ a b : K, η (i (a*b))=η (i a)*η (i b))
    (hη1 : η (i 1)=1) (hzero : ψ (i 0)=1)
    (hadd : ∀ a b : K, ψ (i (a+b))=ψ (i a)*ψ (i b))
    (hn : ∃ t : K, ψ (i t)≠1) :
    let ψK : K → ℂ := fun x => ψ (i x)
    let εK : K → ℂ := fun x => ε (i x)
    let ηK : K → ℂ := fun x => η (i x)
    let A := refinementA ψK εK ηK d
    let B := refinementC ψK εK d*gaussSumK ηK ψK
    (∑ z : L, η (quinticN (4^j) z)*ε (quinticT (4^j) z)*
      ψ (quinticE2 (4^j) z+i d*quinticT (4^j) z))=A^5-5*A^3*B+5*A*B^2 := by
  dsimp only
  let ψK : K → ℂ := fun x => ψ (i x)
  let εK : K → ℂ := fun x => ε (i x)
  let ηK : K → ℂ := fun x => η (i x)
  let w := eulerPolynomialWeight ψK εK ηK d
  calc
    _=∑ z : L, w (quinticBasePoly i j hj hK hL z) := by
      apply Finset.sum_congr rfl
      intro z _
      exact (quinticBasePoly_weight i j hj hK hL ψ ε η d z).symm
    _=monicLogCoeff w 5 5 := quinticBasePoly_sum_logCoeff i j hj hK hL w
    _=_ := by
      unfold w
      rw [euler_log_five ψK εK ηK d hε hη hη1 hzero hadd hn,eulerPower_five]

end QuinticTraceAssembly
end ApnRigidity
