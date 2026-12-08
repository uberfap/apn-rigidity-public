import ApnRigidity.Section81Assembly

open scoped BigOperators Classical

namespace ApnRigidity

section SplitMultiplier
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Every projective triple of nonzero base scalars is represented
uniquely by (x,y,1). The product of its trace and inverse trace is
invariant under common scaling. -/
def splitTraceProduct (x y : K) : K :=
  (x+y+1)*(1/x+1/y+1)

noncomputable def splitTraceMoment (η : K → ℂ) : ℂ :=
  ∑ x ∈ (nonzeroK : Finset K), ∑ y ∈ (nonzeroK : Finset K),
    η (splitTraceProduct x y)

theorem splitTraceProduct_one (x y : K) (hx : x≠0) (hy : y≠0) :
    splitTraceProduct x y=1 ↔ x=1 ∨ y=1 ∨ x=y := by
  have he : (splitTraceProduct x y+1)*(x*y)=(x+1)*(y+1)*(x+y) := by
    unfold splitTraceProduct
    have hR : 1/x+1/y+1=(y+x+x*y)/(x*y) := by
      field_simp [hx,hy] <;> ring
    rw [hR,add_mul,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hx hy)]
    have htwo : (2 : K)=0 := CharP.cast_eq_zero K 2
    linear_combination x*y*htwo
  have h0 : splitTraceProduct x y=1 ↔ splitTraceProduct x y+1=0 := by
    constructor
    · intro h
      rw [h,add_self_charTwo]
    · intro h
      have hh := congrArg (fun z : K => z+1) h
      simpa only [add_assoc,add_self_charTwo,add_zero,zero_add] using hh
  have hprod : splitTraceProduct x y+1=0 ↔ (splitTraceProduct x y+1)*(x*y)=0 := by
    rw [mul_eq_zero,or_iff_left (mul_ne_zero hx hy)]
  rw [h0,hprod,he,mul_eq_zero,mul_eq_zero,or_assoc]
  have ha (a b : K) : a+b=0 ↔ a=b := by
    constructor
    · intro h
      have hh := congrArg (fun z : K => z+b) h
      simpa only [add_assoc,add_self_charTwo,add_zero,zero_add] using hh
    · rintro rfl
      exact add_self_charTwo _
  rw [ha x 1,ha y 1,ha x y]

/-- Complete the nonzero sum of a paired character and an additive
phase; the omitted zero already has zero character weight. -/
theorem inverseCharacter_nonzero_gauss (η ηi ψ : K → ℂ)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hsum : (∑ x : K, ηi x)=0) (a : K) :
    (∑ k ∈ (nonzeroK : Finset K), ηi k*ψ (a*k))=
      η a*gaussSumK ηi ψ := by
  unfold nonzeroK
  rw [nonzero_sum_complete, inverseCharacter_scaled_gauss η ηi ψ hη hzero hsum]
  simp [hη.2.1]

/-- Direct Mellin transform of the cube of the base Kloosterman
sum. This bypasses cubic-extension Euler products and point counts. -/
theorem mellin_ordinaryKl_cube_split (η ηi ψ : K → ℂ)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsum : (∑ x : K, ηi x)=0) :
    mellinTransform ηi (fun k => (ordinaryKl ψ k)^3)=
      (gaussSumK ηi ψ)^2*splitTraceMoment η := by
  classical
  let S : Finset K := nonzeroK
  let G := gaussSumK ηi ψ
  let T (x y : K) := x+y+1
  let R (x y : K) := 1/x+1/y+1
  have hnormalize (k : K) :
      (ordinaryKl ψ k)^3=
        ∑ x ∈ S, ∑ y ∈ S, ∑ t ∈ S,
          ψ (t*T x y+(k/t)*R x y) := by
    unfold ordinaryKl
    change (∑ t ∈ S, ψ (t+k/t))^3=_
    have he :
        (∑ t ∈ S, ψ (t+k/t))^3=
        ∑ t ∈ S, ∑ u ∈ S, ∑ v ∈ S,
          ψ (u+k/u)*ψ (v+k/v)*ψ (t+k/t) := by
      calc
        _=(∑ t ∈ S, ψ (t+k/t))*(∑ u ∈ S, ψ (u+k/u))*
          (∑ v ∈ S, ψ (v+k/v)) := by ring
        _=_ := by
          simp only [Finset.sum_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          ring
    rw [he]
    have hn :
        (∑ t ∈ S, ∑ u ∈ S, ∑ v ∈ S,
          ψ (u+k/u)*ψ (v+k/v)*ψ (t+k/t))=
        ∑ t ∈ S, ∑ x ∈ S, ∑ y ∈ S,
          ψ (t*T x y+(k/t)*R x y) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht0 := (Finset.mem_filter.mp ht).2
      have hu := multiplicative_scale_nonzero_sum
        (fun u : K => ∑ v ∈ S, ψ (u+k/u)*ψ (v+k/v)*ψ (t+k/t)) t ht0
      change (∑ x ∈ S, ∑ v ∈ S, ψ (t*x+k/(t*x))*ψ (v+k/v)*ψ (t+k/t))=∑ u ∈ S, ∑ v ∈ S, ψ (u+k/u)*ψ (v+k/v)*ψ (t+k/t) at hu
      rw [← hu]
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 := (Finset.mem_filter.mp hx).2
      have hv := multiplicative_scale_nonzero_sum
        (fun v : K => ψ (t*x+k/(t*x))*ψ (v+k/v)*ψ (t+k/t)) t ht0
      change (∑ y ∈ S, ψ (t*x+k/(t*x))*ψ (t*y+k/(t*y))*ψ (t+k/t))=∑ v ∈ S, ψ (t*x+k/(t*x))*ψ (v+k/v)*ψ (t+k/t) at hv
      rw [← hv]
      apply Finset.sum_congr rfl
      intro y hy
      have hy0 := (Finset.mem_filter.mp hy).2
      rw [← hadd,← hadd]
      congr 1
      unfold T R
      field_simp [ht0,hx0,hy0] <;> ring
    rw [hn,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  unfold mellinTransform
  change (∑ k ∈ S, ηi k*(ordinaryKl ψ k)^3)=_
  simp_rw [hnormalize,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hreorder :
      (∑ x ∈ S, ∑ k ∈ S, ∑ y ∈ S, ∑ t ∈ S,
        ηi k*ψ (t*T x y+(k/t)*R x y))=
      ∑ x ∈ S, ∑ y ∈ S, ∑ t ∈ S, ∑ k ∈ S,
        ηi k*ψ (t*T x y+(k/t)*R x y) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  rw [hreorder]
  have hinner (x y : K) :
      (∑ t ∈ S, ∑ k ∈ S, ηi k*ψ (t*T x y+(k/t)*R x y))=
        G^2*η (splitTraceProduct x y) := by
    have hk (t : K) (ht : t∈S) :
        (∑ k ∈ S, ηi k*ψ (t*T x y+(k/t)*R x y))=
          (η (R x y)*G)*(ηi t*ψ (T x y*t)) := by
      have ht0 := (Finset.mem_filter.mp ht).2
      calc
        _=∑ k ∈ S, ψ (T x y*t)*(ηi k*ψ ((R x y/t)*k)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [show t*T x y+(k/t)*R x y=T x y*t+(R x y/t)*k by ring,hadd]
          ring
        _=_ := by
          rw [← Finset.mul_sum,inverseCharacter_nonzero_gauss η ηi ψ hη hzero hsum,
            inverseCharacter_div η ηi hη _ _ ht0]
          ring
    calc
      _=∑ t ∈ S, (η (R x y)*G)*(ηi t*ψ (T x y*t)) :=
        Finset.sum_congr rfl hk
      _=_ := by
        rw [← Finset.mul_sum,inverseCharacter_nonzero_gauss η ηi ψ hη hzero hsum]
        unfold splitTraceProduct
        change η (R x y)*G*(η (T x y)*G)=G^2*η (T x y*R x y)
        rw [hη.2.2.1]
        ring
  simp_rw [hinner]
  unfold splitTraceMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

/-- The nontrivial multiplier can be calculated entirely in K:
b_eta = sum_(x,y != 0) eta((x+y+1)(1/x+1/y+1)) - 4s. -/
theorem mellinMultiplier_split (η ηi ψ : K → ℂ)
    (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hn : ∃ t, ψ t≠1)
    (hsum : (∑ x : K, η x)=0) (hsumi : (∑ x : K, ηi x)=0) :
    mellinMultiplier ψ ηi=splitTraceMoment η-4*(Fintype.card K : ℂ) := by
  have hG := inverseCharacter_gauss_product η ηi ψ hη hzero hadd hn hsum
  have hne : gaussSumK ηi ψ≠0 := by
    intro hz
    rw [hz,mul_zero] at hG
    have hc : (Fintype.card K : ℂ)≠0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
    exact hc hG.symm
  have hlin :
      mellinTransform ηi (fun k => (ordinaryKl ψ k)^3-
        4*(Fintype.card K : ℂ)*ordinaryKl ψ k)=
      mellinTransform ηi (fun k => (ordinaryKl ψ k)^3)-
        4*(Fintype.card K : ℂ)*mellinTransform ηi (ordinaryKl ψ) := by
    unfold mellinTransform
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold mellinMultiplier
  rw [hlin,mellin_ordinaryKl_cube_split η ηi ψ hη hzero hadd hsumi,
    mellin_ordinaryKl ηi ψ hη.2.1 hη.2.2.2.1 hadd]
  field_simp [hne] <;> ring

end SplitMultiplier
end ApnRigidity
