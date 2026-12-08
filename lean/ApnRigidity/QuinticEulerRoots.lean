import ApnRigidity.QuinticEulerOrbit
import ApnRigidity.EulerLogValues
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Splits

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section QuinticEulerRoots
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- Every monic irreducible of degree n divides X^(s^n)-X.
Adjoining its root gives a field with an explicit n-element basis. -/
theorem monic_irred_dvd_finite_field_poly (p : K[X])
    (hm : p.Monic) (hi : Irreducible p) :
    p ∣ (X^(Fintype.card K^p.natDegree)-X : K[X]) := by
  classical
  letI : Fact (Irreducible p) := ⟨hi⟩
  let b := (AdjoinRoot.powerBasis' hm).basis
  let e : AdjoinRoot p ≃ (Fin p.natDegree → K) := b.equivFun.toEquiv
  letI : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot p)=Fintype.card K^p.natDegree := by
    rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]
  apply (AdjoinRoot.mk_eq_zero (f:=p)).mp
  rw [map_sub,map_pow,AdjoinRoot.mk_X,← hc,FiniteField.pow_card,sub_self]

/-- Every monic irreducible of degree five has an actual root in
the given quintic field, not just in an auxiliary splitting field. -/
theorem quintic_irred_has_root (i : K →+* L) (j : ℕ)
    (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (p : K[X]) (hm : p.Monic) (hi : Irreducible p) (hd : p.natDegree=5) :
    ∃ z : L, p.eval₂ i z=0 := by
  classical
  let Q : K[X] := X^(Fintype.card L)-X
  have hdiv := monic_irred_dvd_finite_field_poly p hm hi
  rw [hd,hK,← hL] at hdiv
  have hQ : Q≠0 := FiniteField.X_pow_card_sub_X_ne_zero K
    (Fintype.one_lt_card : 1<Fintype.card L)
  have hsmap : (Q.map i).Splits (RingHom.id L) := by
    rw [Polynomial.splits_iff_card_roots]
    have hmap : Q.map i=(X^(Fintype.card L)-X : L[X]) := by
      simp [Q]
    rw [hmap,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq L
        (Fintype.one_lt_card : 1<Fintype.card L)]
    simp
  have hsplit : Q.Splits i := by
    simpa only [RingHom.id_comp] using
      (Polynomial.splits_map_iff i (RingHom.id L)).mp hsmap
  have hs : p.Splits i := Polynomial.splits_of_splits_of_dvd i hQ hsplit hdiv
  apply Polynomial.exists_root_of_splits i hs
  rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
  norm_num

/-- An irreducible polynomial vanishing at z divides every base
polynomial vanishing at z. The proof uses the injective evaluation
map from its adjoined-root field. -/
theorem irred_dvd_of_common_root (i : K →+* L) (z : L) (p q : K[X])
    (hi : Irreducible p) (hp : p.eval₂ i z=0) (hq : q.eval₂ i z=0) :
    p ∣ q := by
  letI : Fact (Irreducible p) := ⟨hi⟩
  let e := AdjoinRoot.lift i z hp
  apply (AdjoinRoot.mk_eq_zero (f:=p)).mp
  apply e.injective
  change AdjoinRoot.lift i z hp (AdjoinRoot.mk p q)=e 0
  rw [AdjoinRoot.lift_mk,hq,map_zero]

/-- The descended orbit polynomial is chosen uniquely by its
image under the base embedding. -/
noncomputable def quinticBasePoly (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) : K[X] :=
  Classical.choose (quinticOrbitPoly_descends i j z hj hK hL)

theorem quinticBasePoly_spec (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) :
    (quinticBasePoly i j hj hK hL z).Monic ∧
    (quinticBasePoly i j hj hK hL z).natDegree=5 ∧
    (quinticBasePoly i j hj hK hL z).map i=quinticOrbitPoly (4^j) z :=
  Classical.choose_spec (quinticOrbitPoly_descends i j z hj hK hL)

theorem quinticBasePoly_root (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) :
    (quinticBasePoly i j hj hK hL z).eval₂ i z=0 := by
  rw [Polynomial.eval₂_eq_eval_map,(quinticBasePoly_spec i j hj hK hL z).2.2]
  exact quinticOrbitPoly_root (4^j) z

theorem quinticBasePoly_nonfixed_irred (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (z : L) (hz : z^(4^j)≠z) :
    Irreducible (quinticBasePoly i j hj hK hL z) := by
  obtain ⟨hm,hd,hmap⟩ := quinticBasePoly_spec i j hj hK hL z
  exact quinticOrbitPoly_irreducible i j z hK hL hz _ hm hd hmap

/-- A root of a monic quintic irreducible cannot lie in the fixed
field. Otherwise its base-field linear factor would be divisible
by the quintic irreducible. -/
theorem quintic_irred_root_nonfixed (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j)
    (p : K[X]) (hm : p.Monic) (hi : Irreducible p) (hd : p.natDegree=5)
    (z : L) (hz : p.eval₂ i z=0) :
    z^(4^j)≠z := by
  classical
  intro hf
  have hmem : z ∈ (quinticFixedDomain j : Finset L) :=
    (mem_quinticFixedDomain j z).mpr hf
  rw [quinticFixedDomain_image i j hj hK] at hmem
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hmem
  have hr : (X+C a : K[X]).eval₂ i z=0 := by
    rw [Polynomial.eval₂_add,Polynomial.eval₂_X,Polynomial.eval₂_C,ha,add_self_charTwo]
  have hdiv := irred_dvd_of_common_root i z p (X+C a) hi hz hr
  have hlt : (X+C a : K[X]).natDegree<p.natDegree := by
    rw [Polynomial.natDegree_X_add_C,hd]
    decide
  exact (hm.not_dvd_of_natDegree_lt (monic_X_add_C a).ne_zero hlt) hdiv

/-- Exact fibres: equality of the descended orbit polynomial and
a monic quintic irreducible is equivalent to being a root. -/
theorem quinticBasePoly_eq_iff_root (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (p : K[X]) (hm : p.Monic) (hi : Irreducible p) (hd : p.natDegree=5)
    (z : L) :
    quinticBasePoly i j hj hK hL z=p ↔ p.eval₂ i z=0 := by
  constructor
  · intro h
    rw [← h]
    exact quinticBasePoly_root i j hj hK hL z
  · intro hz
    let q := quinticBasePoly i j hj hK hL z
    obtain ⟨hq,hqd,_⟩ := quinticBasePoly_spec i j hj hK hL z
    have hdiv := irred_dvd_of_common_root i z p q hi hz
      (quinticBasePoly_root i j hj hK hL z)
    obtain ⟨r,hr⟩ := hdiv
    have hrm : r.Monic := hm.of_mul_monic_left (hr ▸ hq)
    have hdeg := hm.natDegree_mul hrm
    rw [← hr,hqd,hd] at hdeg
    have hr1 : r=1 := (hrm.natDegree_eq_zero_iff_eq_one).mp (by omega)
    rw [hr1,mul_one] at hr
    exact hr

/-- Every monic quintic irreducible has exactly five actual roots.
This is the desired orbit multiplicity, proved from the five
distinct conjugates and the polynomial root bound. -/
theorem quintic_irred_root_card (i : K →+* L) (j : ℕ)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (p : K[X]) (hm : p.Monic) (hi : Irreducible p) (hd : p.natDegree=5) :
    ((Finset.univ : Finset L).filter (fun z => p.eval₂ i z=0)).card=5 := by
  classical
  obtain ⟨z,hz⟩ := quintic_irred_has_root i j hK hL p hm hi hd
  have hzf := quintic_irred_root_nonfixed i j hj hK p hm hi hd z hz
  let S : Finset L := Finset.univ.filter (fun z => p.eval₂ i z=0)
  let O : Finset L := Finset.univ.image (fun a : Fin 5 => z^((4^j)^(a : ℕ)))
  have hO : O.card=5 := by
    unfold O
    rw [Finset.card_image_of_injective _ (quintic_conjugates_injective j z hL hzf)]
    simp
  have hsub : O⊆S := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hstep : ∀ x : L, p.eval₂ i x=0 → p.eval₂ i (x^(4^j))=0 := by
      intro x hx
      have hh := congrArg (quinticFrobHom (L:=L) j) hx
      rw [Polynomial.hom_eval₂,quinticFrobHom_comp_base i j hK,
        quinticFrobHom_apply,map_zero] at hh
      exact hh
    have hr : ∀ n : ℕ, p.eval₂ i (z^((4^j)^n))=0 := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        rw [pow_succ (4^j) n,pow_mul]
        exact hstep _ ih
    exact hr a
  have hupper : S.card≤5 := by
    have hp : p.map i≠0 := (hm.map i).ne_zero
    have hsub' : S⊆(p.map i).roots.toFinset := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
      change (p.map i).eval x=0
      rw [Polynomial.eval_map]
      exact he
    have h := (Finset.card_le_card hsub').trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p.map i)))
    rw [hm.natDegree_map i,hd] at h
    exact h
  have hlower := Finset.card_le_card hsub
  rw [hO] at hlower
  exact le_antisymm hupper hlower

end QuinticEulerRoots
end ApnRigidity
