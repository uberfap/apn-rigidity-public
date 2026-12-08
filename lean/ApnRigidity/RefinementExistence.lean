import ApnRigidity.RefinementFourier
import ApnRigidity.ArtinSchreier

open scoped BigOperators Classical

namespace ApnRigidity

section RefinementExistence
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- A quadratic refinement restricted to a finite additive subgroup.
The function is defined on the whole field, but its values outside
the subgroup do not enter the predicate. -/
def PartialRefinement (ψ : K → ℂ) (H : Finset K) (ε : K → ℂ) : Prop :=
  0 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x+y ∈ H) ∧
  ε 0=1 ∧ ∀ x ∈ H, ∀ y ∈ H, ε (x+y)=ε x*ε y*ψ (x*y)

theorem additive_phase_square_one (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) (x : K) :
    ψ x*ψ x=1 := by
  rw [← hadd,add_self_charTwo,hzero]

/-- A single new additive direction extends the refinement.
Choose a complex square root of the diagonal phase. All four
possible pairs of cosets are verified explicitly. -/
theorem partialRefinement_extend (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (H : Finset K) (ε : K → ℂ) (hH : PartialRefinement ψ H ε)
    (u : K) (hu : u∉H) :
    ∃ H' : Finset K, ∃ ε' : K → ℂ,
      PartialRefinement ψ H' ε' ∧ H ⊆ H' ∧ u∈H' := by
  classical
  obtain ⟨h0,hclosed,hε0,hε⟩ := hH
  obtain ⟨r,hr⟩ : ∃ r : ℂ, r*r=ψ (u*u) := by
    rcases binary_character_values ψ hzero hadd (u*u) with h | h
    · exact ⟨1,by rw [h,one_mul]⟩
    · exact ⟨Complex.I,by rw [h,Complex.I_mul_I]⟩
  let H' := H ∪ H.image (fun x => x+u)
  let ε' : K → ℂ := fun x =>
    if x∈H then ε x else ε (x+u)*r*ψ ((x+u)*u)
  have hTT (x : K) : x+u+u=x := by
    rw [add_assoc,add_self_charTwo,add_zero]
  have hdis (x : K) (hx : x∈H) : x+u∉H := by
    intro he
    have hh := hclosed x hx (x+u) he
    rw [← add_assoc,add_self_charTwo,zero_add] at hh
    exact hu hh
  have hb (x : K) (hx : x∈H) : ε' x=ε x := by simp [ε',hx]
  have ht (x : K) (hx : x∈H) : ε' (x+u)=ε x*r*ψ (x*u) := by
    dsimp [ε']
    rw [if_neg (hdis x hx),hTT]
  have hmem (x : K) : x∈H' ↔ x∈H ∨ ∃ a∈H, a+u=x := by
    simp [H',Finset.mem_image]
  have hin : H ⊆ H' := fun x hx => (hmem x).mpr (Or.inl hx)
  have hshift (x : K) (hx : x∈H) : x+u∈H' :=
    (hmem _).mpr (Or.inr ⟨x,hx,rfl⟩)
  have h01 : u∈H' := by simpa only [zero_add] using hshift 0 h0
  have he10 (x y : K) : (x+u)+y=(x+y)+u := by ring
  have he01 (x y : K) : x+(y+u)=(x+y)+u := by ring
  have he11 (x y : K) : (x+u)+(y+u)=x+y := by
    calc
      _=(x+y)+(u+u) := by ring
      _=_ := by rw [add_self_charTwo,add_zero]
  have hclosed' : ∀ x∈H', ∀ y∈H', x+y∈H' := by
    intro x hx y hy
    rcases (hmem x).mp hx with hx | ⟨a,ha,rfl⟩
    · rcases (hmem y).mp hy with hy | ⟨b,hb',rfl⟩
      · exact hin (hclosed x hx y hy)
      · rw [he01]
        exact hshift _ (hclosed x hx b hb')
    · rcases (hmem y).mp hy with hy | ⟨b,hb',rfl⟩
      · rw [he10]
        exact hshift _ (hclosed a ha y hy)
      · rw [he11]
        exact hin (hclosed a ha b hb')
  have hp (x : K) : ψ x*ψ x=1 :=
    additive_phase_square_one ψ hzero hadd x
  have h00 (x y : K) (hx : x∈H) (hy : y∈H) :
      ε' (x+y)=ε' x*ε' y*ψ (x*y) := by
    rw [hb _ (hclosed x hx y hy),hb x hx,hb y hy,hε x hx y hy]
  have h01' (x y : K) (hx : x∈H) (hy : y∈H) :
      ε' (x+(y+u))=ε' x*ε' (y+u)*ψ (x*(y+u)) := by
    rw [he01,ht _ (hclosed x hx y hy),hb x hx,ht y hy,hε x hx y hy,
      add_mul,mul_add,hadd,hadd]
    ring
  have h10' (x y : K) (hx : x∈H) (hy : y∈H) :
      ε' ((x+u)+y)=ε' (x+u)*ε' y*ψ ((x+u)*y) := by
    rw [add_comm (x+u) y,mul_comm (x+u) y,mul_comm (ε' (x+u)) (ε' y)]
    exact h01' y x hy hx
  have h11' (x y : K) (hx : x∈H) (hy : y∈H) :
      ε' ((x+u)+(y+u))=ε' (x+u)*ε' (y+u)*ψ ((x+u)*(y+u)) := by
    rw [he11,hb _ (hclosed x hx y hy),ht x hx,ht y hy,hε x hx y hy]
    have harg : (x+u)*(y+u)=x*y+x*u+y*u+u*u := by ring
    rw [harg,hadd,hadd,hadd]
    calc
      _=ε x*ε y*ψ (x*y)*1 := by ring
      _=ε x*ε y*ψ (x*y)*((ψ (x*u)*ψ (x*u))*
            (ψ (y*u)*ψ (y*u))*(r*r*ψ (u*u))) := by
        rw [hp,hp,hr,hp]
        ring
      _=_ := by ring
  refine ⟨H',ε',⟨hin h0,hclosed',?_,?_⟩,hin,h01⟩
  · rw [hb 0 h0,hε0]
  · intro x hx y hy
    rcases (hmem x).mp hx with hx | ⟨a,ha,rfl⟩
    · rcases (hmem y).mp hy with hy | ⟨b,hb',rfl⟩
      · exact h00 x y hx hy
      · exact h01' x b hx hb'
    · rcases (hmem y).mp hy with hy | ⟨b,hb',rfl⟩
      · exact h10' a y ha hy
      · exact h11' a b ha hb'

/-- Finite extension induction constructs a refinement without
choosing a basis or assuming a quadratic form over a larger field. -/
theorem quadraticRefinement_exists (ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b) :
    ∃ ε : K → ℂ, IsQuadraticRefinement ψ ε := by
  classical
  have hex : ∀ n : ℕ, n≤Fintype.card K →
      ∃ H : Finset K, ∃ ε : K → ℂ, PartialRefinement ψ H ε ∧ n≤H.card := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{0},fun _ => 1,⟨by simp,?_,rfl,?_⟩,by omega⟩
      · intro x hx y hy
        simp only [Finset.mem_singleton] at hx hy ⊢
        rw [hx,hy,zero_add]
      · intro x hx y hy
        simp only [Finset.mem_singleton] at hx hy
        simp [hx,hy,hzero]
    | succ n ih =>
      intro hn
      obtain ⟨H,ε,hH,hcard⟩ := ih (by omega)
      by_cases hfull : H=(Finset.univ : Finset K)
      · refine ⟨H,ε,hH,?_⟩
        simpa [hfull] using hn
      · have hu : ∃ u : K, u∉H := by
          by_contra h
          apply hfull
          ext x
          simp only [Finset.mem_univ,iff_true]
          by_contra hx
          exact h ⟨x,hx⟩
        obtain ⟨u,hu⟩ := hu
        obtain ⟨H',ε',hH',hsub,hu'⟩ :=
          partialRefinement_extend ψ hzero hadd H ε hH u hu
        have hle : insert u H ⊆ H' := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu'
          · exact hsub hx
        have hc := Finset.card_le_card hle
        rw [Finset.card_insert_of_notMem hu] at hc
        exact ⟨H',ε',hH',by omega⟩
  obtain ⟨H,ε,hH,hcard⟩ := hex (Fintype.card K) (Nat.le_refl _)
  have hfull : H=(Finset.univ : Finset K) :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ H) (by simpa using hcard)
  obtain ⟨_,_,hε0,hε⟩ := hH
  refine ⟨ε,hε0,?_⟩
  intro x y
  exact hε x (by simp [hfull]) y (by simp [hfull])

end RefinementExistence
end ApnRigidity
