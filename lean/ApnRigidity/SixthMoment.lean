import ApnRigidity.MomentConvolution

open scoped BigOperators Classical

namespace ApnRigidity

section SixthMoment
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- At fixed sum q, the three coordinates are x,q+r+x,r. -/
def tripleMomentProduct (q r x : K) : K :=
  x*(q+r+x)*r

def tripleMomentPhase (q r x : K) : K :=
  x*(q+r+x)+(q+r)*r

theorem momentConv_last (f h l : K → ℂ) (q : K) :
    momentConv (momentConv f h) l q=
      ∑ r : K, ∑ x : K, f x*h (q+r+x)*l r := by
  classical
  unfold momentConv
  simp only [Finset.sum_mul]
  let F : K → ℂ := fun a => ∑ x : K, f x*h (a+x)*l (q+a)
  change (∑ a : K, F a)=_
  rw [← Equiv.sum_comp (translationEquivOC q) F]
  apply Finset.sum_congr rfl
  intro r _
  unfold F
  change (∑ x : K, f x*h (r+q+x)*l (q+(r+q)))=_
  have he : q+(r+q)=r := by
    rw [add_comm r q,← add_assoc,add_self_charTwo,zero_add]
  rw [he,add_comm r q]

/-- Three refinement factors at fixed additive sum. The twist is
on the third coordinate only, as in the actual inverse row. -/
theorem momentConv_triple_factor (ψ ε η θ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (q : K) :
    momentConv (momentConv (fun x => η x*ε x) (fun x => η x*ε x))
      (fun x => (η x*θ x)*ε x) q=
      ε q*(∑ r : K, ∑ x : K,
        η (tripleMomentProduct q r x)*θ r*ψ (tripleMomentPhase q r x)) := by
  classical
  rw [momentConv_last]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  have hx : x+(q+r+x)=q+r := by
    rw [add_comm (q+r) x,← add_assoc,add_self_charTwo,zero_add]
  have hr : q+r+r=q := by rw [add_assoc,add_self_charTwo,add_zero]
  have hp := refinement_pair_phase ψ ε hε hzero hadd x (q+r+x)
  rw [hx] at hp
  have ht := refinement_pair_phase ψ ε hε hzero hadd (q+r) r
  rw [hr] at ht
  have hphase : ε x*ε (q+r+x)*ε r=
      ε q*ψ (tripleMomentPhase q r x) := by
    rw [hp]
    calc
      _=(ε (q+r)*ε r)*ψ (x*(q+r+x)) := by ring
      _=_ := by rw [ht,tripleMomentPhase,hadd]; ring
  unfold tripleMomentProduct
  rw [hη,hη]
  calc
    _=(η x*η (q+r+x)*η r)*θ r*(ε x*ε (q+r+x)*ε r) := by ring
    _=_ := by rw [hphase]; ring

/-- All five free coordinates in the sixth moment. Both triple
refinements cancel exactly at the common sum q. -/
theorem mixedRefinementMoment_sixth_expand (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hn : ∃ t, ψ t≠1) :
    (Fintype.card K : ℂ)*mixedRefinementMoment ψ ε η ηi χ 2=
      ∑ u : K, ∑ q : K, ∑ r : K, ∑ x : K, ∑ y : K,
        η (tripleMomentProduct q r x)*ηi (tripleMomentProduct q u y)*χ u*
          ψ (tripleMomentPhase q r x+tripleMomentPhase q u y) := by
  classical
  let δ : K → ℂ := fun x => ε x*ψ x
  let W : K → K → K → K → K → ℂ := fun u q r x y =>
    η (tripleMomentProduct q r x)*ηi (tripleMomentProduct q u y)*χ u*
      ψ (tripleMomentPhase q r x+tripleMomentPhase q u y)
  have hδ := refinement_dual_law ψ ε hε hzero hadd
  rw [mixedRefinementMoment_sixth_conv ψ ε η ηi χ hzero hadd hn]
  have hleft (q : K) :
      momentConv (momentConv (fun x => η x*ε x) (fun x => η x*ε x))
        (fun x => η x*ε x) q=
      ε q*(∑ r : K, ∑ x : K,
        η (tripleMomentProduct q r x)*ψ (tripleMomentPhase q r x)) := by
    simpa only [mul_one] using
      momentConv_triple_factor ψ ε η (fun _ => 1) hε hη.2.2.1 hzero hadd q
  have hright (q : K) :
      momentConv (momentConv (fun x => ηi x*δ x) (fun x => ηi x*δ x))
        (fun x => (ηi x*χ x)*δ x) q=
      δ q*(∑ u : K, ∑ y : K, ηi (tripleMomentProduct q u y)*χ u*
        ψ (tripleMomentPhase q u y)) :=
    momentConv_triple_factor ψ δ ηi χ hδ hη.2.2.2.1 hzero hadd q
  have hsum : (∑ q : K,
      momentConv (momentConv (fun x => η x*ε x) (fun x => η x*ε x))
        (fun x => η x*ε x) q*
      momentConv (momentConv (fun x => ηi x*δ x) (fun x => ηi x*δ x))
        (fun x => (ηi x*χ x)*δ x) q)=
      ∑ q : K, ∑ r : K, ∑ x : K, ∑ u : K, ∑ y : K, W u q r x y := by
    apply Finset.sum_congr rfl
    intro q _
    rw [hleft,hright]
    have hc : ε q*δ q=1 := refinement_inverse ψ ε hε hzero hadd hsquare q
    calc
      _=(ε q*δ q)*
        ((∑ r : K, ∑ x : K, η (tripleMomentProduct q r x)*ψ (tripleMomentPhase q r x))*
         (∑ u : K, ∑ y : K, ηi (tripleMomentProduct q u y)*χ u*
           ψ (tripleMomentPhase q u y))) := by ring
      _=_ := by
        rw [hc,one_mul]
        calc
          _=∑ r : K, (∑ x : K, η (tripleMomentProduct q r x)*ψ (tripleMomentPhase q r x)) *
              (∑ u : K, ∑ y : K, ηi (tripleMomentProduct q u y)*χ u*ψ (tripleMomentPhase q u y)) := by rw [Finset.sum_mul]
          _=_ := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            unfold W
            rw [hadd]
            ring
  change _=∑ u : K, ∑ q : K, ∑ r : K, ∑ x : K, ∑ y : K, W u q r x y
  rw [hsum]
  calc
    _=∑ q : K, ∑ r : K, ∑ u : K, ∑ x : K, ∑ y : K, W u q r x y := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _=∑ q : K, ∑ u : K, ∑ r : K, ∑ x : K, ∑ y : K, W u q r x y := by
      apply Finset.sum_congr rfl
      intro q _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

/-- The two normalized quadratic pair products. The last x
coordinate is t and the last y coordinate is one. -/
def sixthPairX (a t x : K) : K := x*(a+t+1+x)
def sixthPairY (a y : K) : K := y*(a+y)
def sixthPhase (a t b c : K) : K := b+c+(t+1)*(a+t)

theorem tripleMomentProduct_scaleX (u a t x : K) :
    tripleMomentProduct (u*(a+1)) (u*t) (u*x)=u^3*(t*sixthPairX a t x) := by
  unfold tripleMomentProduct sixthPairX
  ring

theorem tripleMomentProduct_scaleY (u a y : K) :
    tripleMomentProduct (u*(a+1)) u (u*y)=u^3*sixthPairY a y := by
  unfold tripleMomentProduct sixthPairY
  have ht : u*(a+1)+u=u*a := by
    rw [mul_add,mul_one,add_assoc,add_self_charTwo,add_zero]
  rw [ht]
  ring

theorem tripleMomentPhase_scale (u a t x y : K) :
    tripleMomentPhase (u*(a+1)) (u*t) (u*x)+
      tripleMomentPhase (u*(a+1)) u (u*y)=
      u^2*sixthPhase a t (sixthPairX a t x) (sixthPairY a y) := by
  unfold tripleMomentPhase sixthPhase sixthPairX sixthPairY
  have ht : u*(a+1)+u=u*a := by
    rw [mul_add,mul_one,add_assoc,add_self_charTwo,add_zero]
  rw [ht]
  have htwo : (2 : K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  ring_nf <;> simp [htwo]

/-- Exact normalization by the last inverse-row coordinate.
The zero scale contributes zero, so all four reindexings are
performed only where multiplication by u is an equivalence. -/
theorem mixedRefinementMoment_sixth_scale (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hψn : ∃ t, ψ t≠1) :
    (Fintype.card K : ℂ)*mixedRefinementMoment ψ ε η ηi χ 2=
      gaussSumK χ ψ*(∑ a : K, ∑ t : K, ∑ x : K, ∑ y : K,
        η (t*sixthPairX a t x)*ηi (sixthPairY a y)*
          χ (sixthPhase a t (sixthPairX a t x) (sixthPairY a y))) := by
  classical
  rw [mixedRefinementMoment_sixth_expand ψ ε η ηi χ hε hη hzero hadd hsquare hψn]
  let W : K → K → K → K → K → ℂ := fun u q r x y =>
    η (tripleMomentProduct q r x)*ηi (tripleMomentProduct q u y)*χ u*
      ψ (tripleMomentPhase q r x+tripleMomentPhase q u y)
  let V : K → K → K → K → K → ℂ := fun u a t x y =>
    η (t*sixthPairX a t x)*ηi (sixthPairY a y)*χ u*
      ψ (u^2*sixthPhase a t (sixthPairX a t x) (sixthPairY a y))
  have he : (∑ u : K, ∑ q : K, ∑ r : K, ∑ x : K, ∑ y : K, W u q r x y)=
      ∑ u : K, ∑ a : K, ∑ t : K, ∑ x : K, ∑ y : K, V u a t x y := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u=0
    · simp [W,V,hu,hχ0]
    · let e : K ≃ K := (translationEquivOC (1 : K)).trans (scaleEquivGC u hu)
      have ht := Equiv.sum_comp e (fun q : K => ∑ r : K, ∑ x : K, ∑ y : K, W u q r x y)
      change (∑ a : K, ∑ r : K, ∑ x : K, ∑ y : K, W u (u*(a+1)) r x y)=_ at ht
      rw [← ht]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Equiv.sum_comp (scaleEquivGC u hu)
        (fun r : K => ∑ x : K, ∑ y : K, W u (u*(a+1)) r x y)]
      apply Finset.sum_congr rfl
      intro t _
      change (∑ x : K, ∑ y : K, W u (u*(a+1)) (u*t) x y)=_
      rw [← Equiv.sum_comp (scaleEquivGC u hu)
        (fun x : K => ∑ y : K, W u (u*(a+1)) (u*t) x y)]
      apply Finset.sum_congr rfl
      intro x _
      change (∑ y : K, W u (u*(a+1)) (u*t) (u*x) y)=_
      rw [← Equiv.sum_comp (scaleEquivGC u hu)
        (fun y : K => W u (u*(a+1)) (u*t) (u*x) y)]
      apply Finset.sum_congr rfl
      intro y _
      change W u (u*(a+1)) (u*t) (u*x) (u*y)=V u a t x y
      unfold W V
      rw [tripleMomentProduct_scaleX,tripleMomentProduct_scaleY,tripleMomentPhase_scale,
        hη.2.2.1,hη.2.2.2.1]
      calc
        _=(η (u^3)*ηi (u^3))*(η (t*sixthPairX a t x)*ηi (sixthPairY a y)*χ u*
          ψ (u^2*sixthPhase a t (sixthPairX a t x) (sixthPairY a y))) := by ring
        _=_ := by rw [hη.2.2.2.2 _ (pow_ne_zero 3 hu),one_mul]
  change (∑ u : K, ∑ q : K, ∑ r : K, ∑ x : K, ∑ y : K, W u q r x y)=_
  rw [he]
  have hswap : (∑ u : K, ∑ a : K, ∑ t : K, ∑ x : K, ∑ y : K, V u a t x y)=
      ∑ a : K, ∑ t : K, ∑ x : K, ∑ y : K, ∑ u : K, V u a t x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  rw [hswap]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold V
  have hf :
      (∑ u : K, η (t*sixthPairX a t x)*ηi (sixthPairY a y)*χ u*
        ψ (u^2*sixthPhase a t (sixthPairX a t x) (sixthPairY a y)))=
      (η (t*sixthPairX a t x)*ηi (sixthPairY a y))*
        (∑ u : K, χ u*ψ (u^2*sixthPhase a t (sixthPairX a t x) (sixthPairY a y))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hf,cubic_scale_square_sum χ ψ hχ0 hmul hcube hn hzero hsquare]
  ring

/-- A product fibre with prescribed sum a, without any restriction
on a or the product b. In particular a=0 has multiplicity one. -/
theorem sixthPair_product_sum (F : K → ℂ) (a : K) :
    (∑ x : K, F (x*(a+x)))=
      ∑ b : K, ((quadraticRoots a b).card : ℂ)*F b := by
  classical
  have he := Finset.sum_fiberwise' (Finset.univ : Finset K)
    (fun x : K => x*(a+x)) F
  rw [← he]
  apply Finset.sum_congr rfl
  intro b _
  have hs : (Finset.univ : Finset K).filter (fun x => x*(a+x)=b)=
      quadraticRoots a b := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_quadraticRoots]
    rw [show x*(a+x)=x^2+a*x by ring]
  rw [hs,Finset.sum_const,nsmul_eq_mul]

/-- Actual normalized fibre of the sixth Mellin moment, before
the constant, one-sign and two-sign terms are separated. -/
noncomputable def sixthMomentFiber (χ : K → ℂ) (k : K) : ℂ :=
  ∑ t ∈ (nonzeroK : Finset K), ∑ b ∈ (nonzeroK : Finset K), ∑ a : K,
    ((quadraticRoots a b).card : ℂ)*
    ((quadraticRoots (a+t+1) (k*b/t)).card : ℂ)*
    χ (sixthPhase a t (k*b/t) b)

theorem sixthPhase_fiber (a t b k : K) (ht : t≠0) :
    sixthPhase a t (k*b/t) b=(1+k/t)*b+(t+1)*(a+t) := by
  unfold sixthPhase
  field_simp [ht] <;> ring

/-- All-frequency normalized sixth-moment formula. This is the
first, unevaluated fibre formula in §83, not the sign evaluation. -/
theorem mixedRefinementMoment_sixth_fiber (ψ ε η ηi χ : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε) (hη : IsInverseCharacterPair η ηi)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ a, ψ (a^2)=ψ a) (hψn : ∃ t, ψ t≠1) :
    (Fintype.card K : ℂ)*mixedRefinementMoment ψ ε η ηi χ 2=
      gaussSumK χ ψ*mellinTransform η (sixthMomentFiber χ) := by
  classical
  rw [mixedRefinementMoment_sixth_scale ψ ε η ηi χ hε hη hχ0 hmul hcube hn
    hzero hadd hsquare hψn]
  congr 1
  let S : Finset K := nonzeroK
  let N (a b : K) : ℂ := (quadraticRoots a b).card
  let W (a t c b : K) : ℂ := η (t*c)*ηi b*χ (sixthPhase a t c b)
  have he : (∑ a : K, ∑ t : K, ∑ x : K, ∑ y : K,
        W a t (sixthPairX a t x) (sixthPairY a y))=
      ∑ a : K, ∑ t : K, ∑ c : K, ∑ b : K,
        N (a+t+1) c*N a b*W a t c b := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    have hy (x : K) : (∑ y : K, W a t (sixthPairX a t x) (sixthPairY a y))=
        ∑ b : K, N a b*W a t (sixthPairX a t x) b :=
      sixthPair_product_sum (fun b => W a t (sixthPairX a t x) b) a
    simp_rw [hy]
    have hx := sixthPair_product_sum
      (fun c => ∑ b : K, N a b*W a t c b) (a+t+1)
    change (∑ x : K, ∑ b : K, N a b*W a t (sixthPairX a t x) b)=_ at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  change (∑ a : K, ∑ t : K, ∑ x : K, ∑ y : K,
    W a t (sixthPairX a t x) (sixthPairY a y))=_
  rw [he]
  have hcut : (∑ a : K, ∑ t : K, ∑ c : K, ∑ b : K,
        N (a+t+1) c*N a b*W a t c b)=
      ∑ a : K, ∑ t ∈ S, ∑ c : K, ∑ b ∈ S,
        N (a+t+1) c*N a b*W a t c b := by
    apply Finset.sum_congr rfl
    intro a _
    have ht : (∑ t : K, ∑ c : K, ∑ b : K, N (a+t+1) c*N a b*W a t c b)=
        ∑ t ∈ S, ∑ c : K, ∑ b : K, N (a+t+1) c*N a b*W a t c b := by
      unfold S nonzeroK
      rw [nonzero_sum_complete]
      simp [W,hη.1]
    rw [ht]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro c _
    unfold S nonzeroK
    rw [nonzero_sum_complete]
    simp [W,hη.2.1]
  rw [hcut]
  have hgroup : (∑ a : K, ∑ t ∈ S, ∑ c : K, ∑ b ∈ S,
        N (a+t+1) c*N a b*W a t c b)=
      ∑ a : K, ∑ t ∈ S, ∑ b ∈ S, ∑ k : K,
        η k*(N a b*N (a+t+1) (k*b/t)*χ (sixthPhase a t (k*b/t) b)) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t ht
    have ht0 := (Finset.mem_filter.mp ht).2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 := (Finset.mem_filter.mp hb).2
    have hh := Equiv.sum_comp (scaleEquivGC (b/t) (div_ne_zero hb0 ht0))
      (fun c : K => N (a+t+1) c*N a b*W a t c b)
    rw [← hh]
    apply Finset.sum_congr rfl
    intro k _
    change N (a+t+1) (b/t*k)*N a b*W a t (b/t*k) b=_
    have hc : b/t*k=k*b/t := by ring
    rw [hc]
    unfold W
    rw [show t*(k*b/t)=k*b by field_simp [ht0] <;> ring,hη.2.2.1]
    calc
      _=(η b*ηi b)*(η k*(N a b*N (a+t+1) (k*b/t)*
        χ (sixthPhase a t (k*b/t) b))) := by ring
      _=_ := by rw [hη.2.2.2.2 b hb0,one_mul]
  rw [hgroup]
  have hswap : (∑ a : K, ∑ t ∈ S, ∑ b ∈ S, ∑ k : K,
      η k*(N a b*N (a+t+1) (k*b/t)*χ (sixthPhase a t (k*b/t) b)))=
      ∑ k : K, η k*sixthMomentFiber χ k := by
    rw [Finset.sum_comm]
    unfold sixthMomentFiber
    -- Bring k out from the remaining three sums by finite commutation.
    calc
      _=∑ t ∈ S, ∑ b ∈ S, ∑ k : K, ∑ a : K,
          η k*(N a b*N (a+t+1) (k*b/t)*χ (sixthPhase a t (k*b/t) b)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _=∑ k : K, ∑ t ∈ S, ∑ b ∈ S, ∑ a : K,
          η k*(N a b*N (a+t+1) (k*b/t)*χ (sixthPhase a t (k*b/t) b)) := by
        have h : (∑ t ∈ S, ∑ b ∈ S, ∑ k : K, ∑ a : K,
          η k*(N a b*N (a+t+1) (k*b/t)*χ (sixthPhase a t (k*b/t) b)))=
          ∑ t ∈ S, ∑ k : K, ∑ b ∈ S, ∑ a : K,
            η k*(N a b*N (a+t+1) (k*b/t)*χ (sixthPhase a t (k*b/t) b)) := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.sum_comm
        rw [h,Finset.sum_comm]
      _=_ := by
        simp only [Finset.mul_sum]
        rfl
  rw [hswap]
  unfold mellinTransform
  rw [nonzero_sum_complete]
  simp [hη.1]

end SixthMoment
end ApnRigidity
