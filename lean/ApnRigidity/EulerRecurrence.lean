import ApnRigidity.EulerDivisors

open scoped BigOperators Classical Polynomial
open Polynomial UniqueFactorizationMonoid

namespace ApnRigidity

section EulerRecurrence
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def monicWeightSum (w : K[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ (monicDegreeSet n : Finset K[X]), w p

/-- A finite logarithmic coefficient: each monic irreducible power
of degree m contributes its prime degree times its weight. The
common bound N is used for every coefficient up to N. -/
noncomputable def monicLogCoeff (w : K[X] → ℂ) (N m : ℕ) : ℂ :=
  ∑ p ∈ (monicIrredSet N : Finset K[X]), ∑ k ∈ Finset.range N,
    if (k+1)*p.natDegree=m then (p.natDegree : ℂ)*w (p^(k+1)) else 0

theorem monic_factor_count_bound (p q : K[X]) (hp : p.Monic)
    (hi : Irreducible p) (hq : q.Monic) :
    (normalizedFactors q).count p≤q.natDegree := by
  classical
  let k := (normalizedFactors q).count p
  have hdiv : p^k ∣ q := (monic_irred_pow_dvd_iff p q hp hi hq k).mpr le_rfl
  obtain ⟨r,hr⟩ := hdiv
  have hm := (hp.pow k).of_mul_monic_left (hr ▸ hq)
  have hd := (hp.pow k).natDegree_mul hm
  rw [← hr,hp.natDegree_pow] at hd
  have hle : k*1≤k*p.natDegree :=
    Nat.mul_le_mul_left k (Irreducible.natDegree_pos hi)
  omega

theorem monic_factor_power_count (p q : K[X]) (hp : p.Monic)
    (hi : Irreducible p) (hq : q.Monic) (N : ℕ) (hn : q.natDegree≤N) :
    (∑ k ∈ Finset.range N, if p^(k+1) ∣ q then (1 : ℕ) else 0)=
      (normalizedFactors q).count p := by
  classical
  let c := (normalizedFactors q).count p
  have hc : c≤N := (monic_factor_count_bound p q hp hi hq).trans hn
  simp_rw [monic_irred_pow_dvd_iff p q hp hi hq]
  change (∑ k ∈ Finset.range N, if k+1≤c then (1 : ℕ) else 0)=c
  rw [← Finset.sum_filter]
  have hs : (Finset.range N).filter (fun k => k+1≤c)=Finset.range c := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hs]
  simp

theorem monic_factor_count_degree_bound (q : K[X]) (hq : q.Monic)
    (N : ℕ) (hn : q.natDegree≤N) :
    (∑ p ∈ (monicIrredSet N : Finset K[X]),
      (normalizedFactors q).count p*p.natDegree)=q.natDegree := by
  classical
  have hs : ∀ p ∈ normalizedFactors q, p∈(monicIrredSet N : Finset K[X]) := by
    intro p hp
    obtain ⟨hm,hd,hi⟩ := (mem_monicIrredSet _ _).mp
      (monic_factor_mem_irredSet q hq p hp)
    exact (mem_monicIrredSet _ _).mpr ⟨hm,hd.trans hn,hi⟩
  rw [multiset_degree_count_sum _ _ hs,monic_factor_degree_sum q hq]

/-- Every monic polynomial is counted with its degree by marking
an irreducible power divisor, weighting the mark by prime degree. -/
theorem monic_marked_divisor_weight (w : K[X] → ℂ) (q : K[X])
    (hq : q.Monic) (N : ℕ) (hn : q.natDegree≤N) :
    (q.natDegree : ℂ)*w q=
      ∑ p ∈ (monicIrredSet N : Finset K[X]), ∑ k ∈ Finset.range N,
        if p^(k+1) ∣ q then (p.natDegree : ℂ)*w q else 0 := by
  classical
  have he := congrArg (fun n : ℕ => (n : ℂ))
    (monic_factor_count_degree_bound q hq N hn)
  push_cast at he
  rw [← he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hm,_,hi⟩ := (mem_monicIrredSet _ _).mp hp
  have hs : (∑ k ∈ Finset.range N, if p^(k+1) ∣ q then (p.natDegree : ℂ)*w q else 0)=
      (∑ k ∈ Finset.range N, if p^(k+1) ∣ q then (1 : ℂ) else 0)*
        ((p.natDegree : ℂ)*w q) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : p^(k+1) ∣ q <;> simp [h]
  rw [hs]
  have hc' : (∑ k ∈ Finset.range N, if p^(k+1) ∣ q then (1 : ℂ) else 0)=
      ((normalizedFactors q).count p : ℂ) := by
    have hc := congrArg (fun n : ℕ => (n : ℂ))
      (monic_factor_power_count p q hm hi hq N hn)
    push_cast at hc
    have he : (∑ k ∈ Finset.range N, ((if p^(k+1) ∣ q then (1 : ℕ) else 0) : ℂ))=
        ∑ k ∈ Finset.range N, if p^(k+1) ∣ q then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : p^(k+1) ∣ q <;> simp [h]
    exact hc
  rw [hc']
  ring

/-- Summing over the remaining monic quotient evaluates every
marked divisor contribution, with no division by the weight. -/
theorem monic_marked_divisor_sum (w : K[X] → ℂ)
    (hw : ∀ p q : K[X], p.Monic → q.Monic → w (p*q)=w p*w q)
    (n : ℕ) (p : K[X]) (hp : p.Monic) (k : ℕ) :
    (∑ q ∈ (monicDegreeSet n : Finset K[X]),
        if p^k ∣ q then (p.natDegree : ℂ)*w q else 0)=
      if k*p.natDegree≤n then (p.natDegree : ℂ)*w (p^k)*
        monicWeightSum w (n-k*p.natDegree) else 0 := by
  classical
  rw [← Finset.sum_filter]
  by_cases h : k*p.natDegree≤n
  · rw [if_pos h,monic_divisor_sum _ (p^k) (hp.pow k) n (by
        rw [hp.natDegree_pow]; exact h),hp.natDegree_pow]
    unfold monicWeightSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hw _ _ (hp.pow k) ((mem_monicDegreeSet _ _).mp hr).1]
    ring
  · rw [if_neg h,monic_divisor_sum_empty _ (p^k) (hp.pow k) n (by
      rw [hp.natDegree_pow]; omega)]

/-- Finite weighted logarithmic-derivative recurrence, proved by
marking irreducible power divisors and reindexing by the quotient.
It is valid for any multiplicative monic weight and any common
degree bound N. No analytic or formal infinite product is used. -/
theorem monic_weight_recurrence (w : K[X] → ℂ)
    (hw : ∀ p q : K[X], p.Monic → q.Monic → w (p*q)=w p*w q)
    (N n : ℕ) (hn : n≤N) :
    (n : ℂ)*monicWeightSum w n=
      ∑ m ∈ Finset.range (n+1), monicLogCoeff w N m*monicWeightSum w (n-m) := by
  classical
  let I : Finset K[X] := monicIrredSet N
  let D : Finset K[X] := monicDegreeSet n
  let h : K[X] → ℕ → K[X] → ℂ := fun p k q =>
    if p^(k+1) ∣ q then (p.natDegree : ℂ)*w q else 0
  let t : K[X] → ℕ → ℂ := fun p k =>
    if (k+1)*p.natDegree≤n then (p.natDegree : ℂ)*w (p^(k+1))*
      monicWeightSum w (n-(k+1)*p.natDegree) else 0
  have ha : (n : ℂ)*monicWeightSum w n=∑ q ∈ D, ∑ p ∈ I, ∑ k ∈ Finset.range N, h p k q := by
    unfold monicWeightSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hm,hd⟩ := (mem_monicDegreeSet n q).mp hq
    have he := monic_marked_divisor_weight w q hm N (hd.symm ▸ hn)
    rw [hd] at he
    exact he
  have hb : (∑ q ∈ D, ∑ p ∈ I, ∑ k ∈ Finset.range N, h p k q)=
      ∑ p ∈ I, ∑ k ∈ Finset.range N, t p k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact monic_marked_divisor_sum w hw n p ((mem_monicIrredSet _ _).mp hp).1 (k+1)
  have hc :
      (∑ m ∈ Finset.range (n+1), monicLogCoeff w N m*monicWeightSum w (n-m))=
        ∑ p ∈ I, ∑ k ∈ Finset.range N, t p k := by
    unfold monicLogCoeff
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    let e := (k+1)*p.natDegree
    change (∑ m ∈ Finset.range (n+1),
      (if e=m then (p.natDegree : ℂ)*w (p^(k+1)) else 0)*monicWeightSum w (n-m))=_
    by_cases he : e≤n
    · change _=if e≤n then _ else 0
      rw [if_pos he,Finset.sum_eq_single e]
      · simp [e]
      · intro m _ hm
        rw [if_neg (Ne.symm hm),zero_mul]
      · intro hm
        exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le he)))
    · change _=if e≤n then _ else 0
      rw [if_neg he]
      apply Finset.sum_eq_zero
      intro m hm
      have hne : e≠m := by
        have hlt := Finset.mem_range.mp hm
        omega
      rw [if_neg hne,zero_mul]
  exact ha.trans (hb.trans hc.symm)

theorem monicLogCoeff_zero (w : K[X] → ℂ) (N : ℕ) :
    monicLogCoeff w N 0=0 := by
  classical
  unfold monicLogCoeff
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro k _
  have hpos : 0<p.natDegree := Irreducible.natDegree_pos
    ((mem_monicIrredSet N p).mp hp).2.2
  rw [if_neg (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos k) hpos))]

end EulerRecurrence
end ApnRigidity
