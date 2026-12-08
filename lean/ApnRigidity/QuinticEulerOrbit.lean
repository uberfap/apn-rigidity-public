import ApnRigidity.EulerPolynomialWeight
import ApnRigidity.FixedFieldTransport
import Mathlib.Algebra.CharP.Frobenius

open scoped BigOperators Classical Polynomial
open Polynomial

namespace ApnRigidity

section QuinticEulerOrbit
variable {K L : Type*} [Field K] [CharP K 2] [Fintype K]
    [Field L] [CharP L 2] [Fintype L]

/-- The actual product over the five conjugates, including fixed
points with their multiplicity five. -/
noncomputable def quinticOrbitPoly (s : ℕ) (z : L) : L[X] :=
  (X+C z)*(X+C (z^s))*(X+C (z^(s^2)))*(X+C (z^(s^3)))*(X+C (z^(s^4)))

theorem quinticOrbitPoly_monic (s : ℕ) (z : L) :
    (quinticOrbitPoly s z).Monic := by
  unfold quinticOrbitPoly
  exact ((((monic_X_add_C _).mul (monic_X_add_C _)).mul
    (monic_X_add_C _)).mul (monic_X_add_C _)).mul (monic_X_add_C _)

theorem quinticOrbitPoly_degree (s : ℕ) (z : L) :
    (quinticOrbitPoly s z).natDegree=5 := by
  unfold quinticOrbitPoly
  have h (a : L) : (X+C a : L[X]).Monic := monic_X_add_C a
  have h2 := (h z).mul (h (z^s))
  have h3 := h2.mul (h (z^(s^2)))
  have h4 := h3.mul (h (z^(s^3)))
  rw [h4.natDegree_mul (h (z^(s^4))),h3.natDegree_mul (h (z^(s^3))),
    h2.natDegree_mul (h (z^(s^2))),(h z).natDegree_mul (h (z^s))]
  rw [Polynomial.natDegree_X_add_C (z^s),Polynomial.natDegree_X_add_C (z^(s^2)),
    Polynomial.natDegree_X_add_C (z^(s^3)),Polynomial.natDegree_X_add_C (z^(s^4)),
    Polynomial.natDegree_X_add_C z]

theorem eulerCoeff1_linear (a : L) : eulerCoeff1 (X+C a)=a := by
  rw [eulerCoeff1_of_degree _ 1 (by decide) (Polynomial.natDegree_X_add_C a)]
  simp

theorem eulerCoeff2_linear (a : L) : eulerCoeff2 (X+C a)=0 :=
  eulerCoeff2_degree_one _ (Polynomial.natDegree_X_add_C a)

theorem quinticOrbitPoly_constant (s : ℕ) (z : L) :
    (quinticOrbitPoly s z).coeff 0=quinticN s z := by
  unfold quinticOrbitPoly quinticN
  simp only [Polynomial.mul_coeff_zero,Polynomial.coeff_add,
    Polynomial.coeff_X_zero,Polynomial.coeff_C_zero,zero_add]

theorem quinticOrbitPoly_first (s : ℕ) (z : L) :
    eulerCoeff1 (quinticOrbitPoly s z)=quinticT s z := by
  unfold quinticOrbitPoly quinticT
  have h (a : L) : (X+C a : L[X]).Monic := monic_X_add_C a
  have h2 := (h z).mul (h (z^s))
  have h3 := h2.mul (h (z^(s^2)))
  have h4 := h3.mul (h (z^(s^3)))
  rw [eulerCoeff1_mul _ _ h4 (h (z^(s^4))),eulerCoeff1_mul _ _ h3 (h (z^(s^3))),
    eulerCoeff1_mul _ _ h2 (h (z^(s^2))),eulerCoeff1_mul _ _ (h z) (h (z^s))]
  simp only [eulerCoeff1_linear]

theorem quinticOrbitPoly_second (s : ℕ) (z : L) :
    eulerCoeff2 (quinticOrbitPoly s z)=quinticE2 s z := by
  unfold quinticOrbitPoly quinticE2
  have h (a : L) : (X+C a : L[X]).Monic := monic_X_add_C a
  have h2 := (h z).mul (h (z^s))
  have h3 := h2.mul (h (z^(s^2)))
  have h4 := h3.mul (h (z^(s^3)))
  rw [eulerCoeff2_mul _ _ h4 (h (z^(s^4))),eulerCoeff2_mul _ _ h3 (h (z^(s^3))),
    eulerCoeff2_mul _ _ h2 (h (z^(s^2))),eulerCoeff2_mul _ _ (h z) (h (z^s))]
  simp only [eulerCoeff1_mul _ _ h3 (h (z^(s^3))),
    eulerCoeff1_mul _ _ h2 (h (z^(s^2))),eulerCoeff1_mul _ _ (h z) (h (z^s)),
    eulerCoeff1_linear,eulerCoeff2_linear,zero_add,add_zero]
  ring

/-- The s-power Frobenius as an actual ring homomorphism. -/
noncomputable def quinticFrobHom (j : ℕ) : L →+* L :=
  iterateFrobenius L 2 (2*j)

theorem quinticFrobHom_apply (j : ℕ) (z : L) :
    quinticFrobHom j z=z^(4^j) := by
  unfold quinticFrobHom
  rw [iterateFrobenius_def,pow_mul (2 : ℕ) 2 j]
  norm_num

theorem quinticFrobHom_comp_base (i : K →+* L) (j : ℕ)
    (hK : Fintype.card K=4^j) :
    (quinticFrobHom (L:=L) j).comp i=i := by
  ext a
  change quinticFrobHom j (i a)=i a
  rw [quinticFrobHom_apply,← map_pow,← hK,FiniteField.pow_card]

/-- Frobenius permutes the five factors, so every coefficient of
the orbit polynomial belongs to the actual fixed field. -/
theorem quinticOrbitPoly_map_fixed (j : ℕ) (z : L)
    (hL : Fintype.card L=(4^j)^5) :
    (quinticOrbitPoly (4^j) z).map (quinticFrobHom j)=
      quinticOrbitPoly (4^j) z := by
  have hp : z^((4^j)^5)=z := by rw [← hL]; exact FiniteField.pow_card z
  have hs : ∀ n : ℕ, (z^((4^j)^n))^(4^j)=z^((4^j)^(n+1)) := by
    intro n
    rw [← pow_mul,pow_succ]
  have h2 : (z^(4^j))^(4^j)=z^((4^j)^2) := by rw [← pow_mul,pow_two]
  unfold quinticOrbitPoly
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
    quinticFrobHom_apply,h2,hs 2,hs 3,hs 4,hp]
  ring

theorem quinticOrbitPoly_coeff_fixed (j : ℕ) (z : L)
    (hL : Fintype.card L=(4^j)^5) (m : ℕ) :
    ((quinticOrbitPoly (4^j) z).coeff m)^(4^j)=
      (quinticOrbitPoly (4^j) z).coeff m := by
  have h := congrArg (fun p : L[X] => p.coeff m)
    (quinticOrbitPoly_map_fixed j z hL)
  change ((quinticOrbitPoly (4^j) z).map (quinticFrobHom j)).coeff m=_ at h
  rw [Polynomial.coeff_map,quinticFrobHom_apply] at h
  exact h

theorem quinticOrbitPoly_root (s : ℕ) (z : L) :
    (quinticOrbitPoly s z).eval z=0 := by
  unfold quinticOrbitPoly
  simp [Polynomial.eval_mul,Polynomial.eval_add,add_self_charTwo]

/-- Every base polynomial vanishing at a nonfixed element has
all five distinct conjugates as roots. This supplies the full
degree-five lower bound, not only the earlier cubic exclusion. -/
theorem quintic_base_root_degree_ge (i : K →+* L) (j : ℕ) (z : L)
    (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hz : z^(4^j)≠z) (p : K[X]) (hp : p≠0)
    (he : p.eval₂ i z=0) :
    5≤p.natDegree := by
  classical
  let S : Finset L := Finset.univ.image (fun a : Fin 5 => z^((4^j)^(a : ℕ)))
  have hS : S.card=5 := by
    unfold S
    rw [Finset.card_image_of_injective _ (quintic_conjugates_injective j z hL hz)]
    simp
  have hstep : ∀ x : L, p.eval₂ i x=0 → p.eval₂ i (x^(4^j))=0 := by
    intro x hx
    have hh := congrArg (quinticFrobHom (L:=L) j) hx
    rw [Polynomial.hom_eval₂,quinticFrobHom_comp_base i j hK,
      quinticFrobHom_apply,map_zero] at hh
    exact hh
  have hr : ∀ n : ℕ, p.eval₂ i (z^((4^j)^n))=0 := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [pow_succ (4^j) n,pow_mul]
      exact hstep _ ih
  have hpmap : p.map i≠0 := by
    intro h
    exact hp ((Polynomial.map_eq_zero_iff i.injective).mp h)
  have hsub : S ⊆ (p.map i).roots.toFinset := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hpmap]
    change (p.map i).eval (z^((4^j)^(a : ℕ)))=0
    rw [Polynomial.eval_map]
    exact hr _
  have hle := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p.map i)))
  rw [hS] at hle
  exact hle.trans Polynomial.natDegree_map_le

/-- Descend the actual orbit polynomial to K using its fixed
coefficients and the explicit coefficient-vector bijection. -/
theorem quinticOrbitPoly_descends (i : K →+* L) (j : ℕ) (z : L)
    (hj : j≠0) (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5) :
    ∃ p : K[X], p.Monic ∧ p.natDegree=5 ∧ p.map i=quinticOrbitPoly (4^j) z := by
  classical
  let P := quinticOrbitPoly (4^j) z
  have hcoeff : ∀ a : Fin 5, ∃ b : K, i b=P.coeff a := by
    intro a
    have hm : P.coeff a ∈ (quinticFixedDomain j : Finset L) :=
      (mem_quinticFixedDomain j _).mpr (quinticOrbitPoly_coeff_fixed j z hL a)
    rw [quinticFixedDomain_image i j hj hK] at hm
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hm
    exact ⟨b,hb⟩
  let f : Fin 5 → K := fun a => Classical.choose (hcoeff a)
  refine ⟨monicCoeffPoly 5 f,monicCoeffPoly_monic 5 f,monicCoeffPoly_natDegree 5 f,?_⟩
  ext m
  rw [Polynomial.coeff_map]
  rcases lt_trichotomy m 5 with hm | hm | hm
  · have h := Classical.choose_spec (hcoeff ⟨m,hm⟩)
    rw [show m=(⟨m,hm⟩ : Fin 5).val from rfl,monicCoeffPoly_coeff_lt]
    exact h
  · subst m
    rw [monicCoeffPoly_coeff_top,map_one,← quinticOrbitPoly_degree (4^j) z,
      (quinticOrbitPoly_monic (4^j) z).coeff_natDegree]
  · rw [monicCoeffPoly_coeff_gt _ _ _ hm,map_zero]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [quinticOrbitPoly_degree]
    exact hm

/-- The descended orbit polynomial of a nonfixed point is
irreducible. The proof uses the actual root-degree lower bound. -/
theorem quinticOrbitPoly_irreducible (i : K →+* L) (j : ℕ) (z : L)
    (hK : Fintype.card K=4^j) (hL : Fintype.card L=(4^j)^5)
    (hz : z^(4^j)≠z) (p : K[X]) (hp : p.Monic) (hd : p.natDegree=5)
    (hmap : p.map i=quinticOrbitPoly (4^j) z) :
    Irreducible p := by
  rw [hp.irreducible_iff_natDegree]
  refine ⟨?_,?_⟩
  · intro h
    rw [h,Polynomial.natDegree_one] at hd
    omega
  · intro f g hf hg he
    have hr : p.eval₂ i z=0 := by
      rw [Polynomial.eval₂_eq_eval_map,hmap]
      exact quinticOrbitPoly_root (4^j) z
    have hr' : f.eval₂ i z*g.eval₂ i z=0 := by
      rw [← Polynomial.eval₂_mul,he,hr]
    have hdeg := hf.natDegree_mul hg
    rw [he,hd] at hdeg
    rcases mul_eq_zero.mp hr' with h | h
    · have hle := quintic_base_root_degree_ge i j z hK hL hz f hf.ne_zero h
      right
      omega
    · have hle := quintic_base_root_degree_ge i j z hK hL hz g hg.ne_zero h
      left
      omega

end QuinticEulerOrbit
end ApnRigidity
