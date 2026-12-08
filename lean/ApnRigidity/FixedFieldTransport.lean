import ApnRigidity.TraceZeroFirstMoment
import ApnRigidity.GaussSign

open scoped BigOperators Classical

namespace ApnRigidity

section FixedFieldTransport
variable {K L : Type*} [Field K] [Fintype K] [CharP K 2]
    [Field L] [Fintype L] [CharP L 2]

/-- The embedded base field equals the actual Frobenius-fixed set. -/
theorem quinticFixedDomain_image (i : K →+* L) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j) :
    (quinticFixedDomain j : Finset L)=Finset.univ.image i := by
  classical
  have hsub : (Finset.univ : Finset K).image i ⊆ quinticFixedDomain j := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    apply (mem_quinticFixedDomain j _).mpr
    rw [← map_pow,← hK,FiniteField.pow_card]
  have hcard : ((Finset.univ : Finset K).image i).card=
      (quinticFixedDomain j : Finset L).card := by
    rw [Finset.card_image_of_injective _ i.injective,Finset.card_univ,
      hK,quinticFixedDomain_card i j hj hK]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

theorem fixedNonzero_image (i : K →+* L) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j) :
    (fixedNonzero j : Finset L)=(Finset.univ.filter (fun x : K => x≠0)).image i := by
  classical
  unfold fixedNonzero
  rw [quinticFixedDomain_image i j hj hK]
  ext x
  simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hx0,y,rfl⟩
    exact ⟨y,fun h => hx0 (by rw [h,map_zero]),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨fun h => hy (i.injective (h.trans i.map_zero.symm)),y,rfl⟩

theorem quinticFixed_sum_transport (i : K →+* L) (j : ℕ) (f : L → ℂ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j) :
    (∑ x ∈ (quinticFixedDomain j : Finset L), f x)=∑ t : K, f (i t) := by
  classical
  rw [quinticFixedDomain_image i j hj hK,Finset.sum_image]
  exact fun _ _ _ _ h => i.injective h

theorem fixedNonzero_sum_transport (i : K →+* L) (j : ℕ) (f : L → ℂ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j) :
    (∑ x ∈ (fixedNonzero j : Finset L), f x)=
      ∑ t ∈ Finset.univ.filter (fun x : K => x≠0), f (i t) := by
  classical
  rw [fixedNonzero_image i j hj hK,Finset.sum_image]
  exact fun _ _ _ _ h => i.injective h

theorem fixedGoldZero_transport (i : K →+* L) (ψ : L → ℂ) (j : ℕ) (b : K)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j) :
    fixedGoldZero ψ j (i b)=goldW (fun t : K => ψ (i t)) b 0 := by
  classical
  unfold fixedGoldZero goldW
  rw [quinticFixed_sum_transport i j _ hj hK]
  apply Finset.sum_congr rfl
  intro t _
  simp [map_mul,map_pow]

/-- The restriction of an absolute additive character to the
embedded base field is nontrivial, because the relative degree is odd. -/
theorem quintic_restriction_nontrivial (i : K →+* L) (ψ : L → ℂ) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j) (hcard : Fintype.card L=(4^j)^5)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    ∃ t : K, ψ (i t) ≠ 1 := by
  classical
  obtain ⟨t,ht⟩ := hnontrivial
  have hmem : quinticT (4^j) t ∈ (quinticFixedDomain j : Finset L) :=
    (mem_quinticFixedDomain j _).mpr (quinticT_fixed j t hcard)
  rw [quinticFixedDomain_image i j hj hK] at hmem
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hmem
  refine ⟨a,?_⟩
  rw [ha,additive_quintic_trace ψ j hzero hadd hsquare]
  exact ht

/-- The scalar average is now literally over the original base
field K, rather than a second independently parameterized field. -/
theorem traceZeroWalsh_weighted_base (i : K →+* L) (ψ ν : L → ℂ) (j : ℕ)
    (hj : j ≠ 0) (hK : Fintype.card K=4^j)
    (hcard : Fintype.card L=(4^j)^5)
    (hν : ∀ t a : L, t ≠ 0 → ν (t^3*a)=ν a)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hnontrivial : ∃ t, ψ t ≠ 1) :
    (((4 : ℂ)^j)-1)*
      (∑ a ∈ (traceZeroNonzero j : Finset L),
        ν (quinticN (4^j) a)*traceZeroWalsh ψ j a)=
      (((4 : ℂ)^j)^2-1)*
        (∑ b ∈ Finset.univ.filter (fun x : K => x≠0),
          ν (i (1/b))*goldW (fun x : K => ψ (i x)) b 0) := by
  classical
  have he := traceZeroWalsh_weighted_first i ψ ν j hj hK hcard hν
    hzero hadd hsquare hnontrivial
  have h0 : (0 : L) ∈ (quinticFixedDomain j : Finset L) := by
    apply (mem_quinticFixedDomain j 0).mpr
    exact zero_pow (pow_ne_zero _ (by decide : (4 : ℕ) ≠ 0))
  have hcard0 : ((fixedNonzero j : Finset L).card : ℂ)=(4 : ℂ)^j-1 := by
    have hc := Finset.card_erase_add_one h0
    change (fixedNonzero j : Finset L).card+1=(quinticFixedDomain j : Finset L).card at hc
    rw [quinticFixedDomain_card i j hj hK] at hc
    have hc' := congrArg (fun n : ℕ => (n : ℂ)) hc
    push_cast at hc'
    linear_combination hc'
  rw [hcard0,fixedNonzero_sum_transport i j _ hj hK] at he
  have hsum : (∑ b ∈ Finset.univ.filter (fun x : K => x≠0),
      ν (1/i b)*fixedGoldZero ψ j (i b))=
      ∑ b ∈ Finset.univ.filter (fun x : K => x≠0),
        ν (i (1/b))*goldW (fun x : K => ψ (i x)) b 0 := by
    apply Finset.sum_congr rfl
    intro b _
    rw [fixedGoldZero_transport i ψ j b hj hK, map_div₀ i (1 : K) b, map_one]
  rw [hsum] at he
  exact he

end FixedFieldTransport
end ApnRigidity
