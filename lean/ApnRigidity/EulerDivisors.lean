import ApnRigidity.EulerDegreeSum
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

open scoped BigOperators Classical Polynomial
open Polynomial UniqueFactorizationMonoid

namespace ApnRigidity

section EulerDivisors
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def monicDegreeSet (n : ℕ) : Finset K[X] :=
  Finset.univ.image (monicCoeffPoly n)

theorem mem_monicDegreeSet (n : ℕ) (p : K[X]) :
    p ∈ monicDegreeSet n ↔ p.Monic ∧ p.natDegree=n := by
  classical
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨monicCoeffPoly_monic n f,monicCoeffPoly_natDegree n f⟩
  · rintro ⟨hm,hd⟩
    exact Finset.mem_image.mpr ⟨fun i : Fin n => p.coeff i,Finset.mem_univ _,
      monicCoeffPoly_recover n p hm hd⟩

noncomputable def monicBoundedSet (n : ℕ) : Finset K[X] :=
  (Finset.range (n+1)).biUnion (monicDegreeSet (K:=K))

theorem mem_monicBoundedSet (n : ℕ) (p : K[X]) :
    p ∈ monicBoundedSet n ↔ p.Monic ∧ p.natDegree≤n := by
  classical
  unfold monicBoundedSet
  constructor
  · intro h
    obtain ⟨k,hk,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hm,hd⟩ := (mem_monicDegreeSet k p).mp hp
    exact ⟨hm,by rw [hd]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩
  · rintro ⟨hm,hd⟩
    exact Finset.mem_biUnion.mpr ⟨p.natDegree,Finset.mem_range.mpr
      (Nat.lt_succ_of_le hd),(mem_monicDegreeSet _ _).mpr ⟨hm,rfl⟩⟩

noncomputable def monicIrredSet (n : ℕ) : Finset K[X] :=
  (monicBoundedSet n).filter Irreducible

theorem mem_monicIrredSet (n : ℕ) (p : K[X]) :
    p ∈ monicIrredSet n ↔ p.Monic ∧ p.natDegree≤n ∧ Irreducible p := by
  classical
  simp only [monicIrredSet,Finset.mem_filter,mem_monicBoundedSet,and_assoc]

theorem eulerDegreeSum_monic (ψ ε η : K → ℂ) (d : K) (n : ℕ) :
    eulerDegreeSum ψ ε η d n=
      ∑ p ∈ (monicDegreeSet n : Finset K[X]), eulerPolynomialWeight ψ ε η d p := by
  classical
  unfold eulerDegreeSum monicDegreeSet
  rw [Finset.sum_image]
  exact fun _ _ _ _ h => monicCoeffPoly_injective n h

/-- A monic divisor has a monic quotient of the complementary
degree. This is the exact finite substitution used in the recurrence. -/
theorem monic_divisor_sum (f : K[X] → ℂ) (p : K[X]) (hp : p.Monic)
    (n : ℕ) (hd : p.natDegree≤n) :
    (∑ q ∈ (monicDegreeSet n : Finset K[X]).filter (fun q => p ∣ q), f q)=
      ∑ r ∈ (monicDegreeSet (n-p.natDegree) : Finset K[X]), f (p*r) := by
  classical
  symm
  apply Finset.sum_bij (fun r _ => p*r)
  · intro r hr
    obtain ⟨hm,hdeg⟩ := (mem_monicDegreeSet _ r).mp hr
    apply Finset.mem_filter.mpr
    exact ⟨(mem_monicDegreeSet n _).mpr ⟨hp.mul hm,by
      rw [hp.natDegree_mul hm,hdeg]; omega⟩,⟨r,rfl⟩⟩
  · intro r _ t _ h
    exact mul_left_cancel₀ hp.ne_zero h
  · intro q hq
    obtain ⟨hq0,hdiv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm,hdeg⟩ := (mem_monicDegreeSet n q).mp hq0
    obtain ⟨r,hr⟩ := hdiv
    have hrm : r.Monic := hp.of_mul_monic_left (hr ▸ hm)
    have hrd := hp.natDegree_mul hrm
    rw [← hr,hdeg] at hrd
    exact ⟨r,(mem_monicDegreeSet _ _).mpr ⟨hrm,by omega⟩,hr.symm⟩
  · intros
    rfl

theorem monic_divisor_sum_empty (f : K[X] → ℂ) (p : K[X]) (hp : p.Monic)
    (n : ℕ) (hd : n<p.natDegree) :
    (∑ q ∈ (monicDegreeSet n : Finset K[X]).filter (fun q => p ∣ q), f q)=0 := by
  classical
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨hq0,hdiv⟩ := Finset.mem_filter.mp hq
  obtain ⟨hm,hdeg⟩ := (mem_monicDegreeSet n q).mp hq0
  exact False.elim ((hp.not_dvd_of_natDegree_lt hm.ne_zero (by rw [hdeg]; exact hd)) hdiv)

theorem eulerPolynomialWeight_pow (ψ ε η : K → ℂ)
    (hε : IsQuadraticRefinement ψ ε)
    (hη : ∀ a b, η (a*b)=η a*η b) (hη1 : η 1=1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (d : K) (p : K[X]) (hp : p.Monic) (k : ℕ) :
    eulerPolynomialWeight ψ ε η d (p^k)=(eulerPolynomialWeight ψ ε η d p)^k := by
  induction k with
  | zero =>
    have h1 : eulerCoeff1 (1 : K[X])=0 := by
      unfold eulerCoeff1
      rw [Polynomial.coeff_reverse,Polynomial.natDegree_one,Polynomial.revAt_eq_self_of_lt (by decide : 0<1)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_one]; decide)
    have h2 : eulerCoeff2 (1 : K[X])=0 := by
      unfold eulerCoeff2
      rw [Polynomial.coeff_reverse,Polynomial.natDegree_one,Polynomial.revAt_eq_self_of_lt (by decide : 0<2)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_one]; decide)
    simp only [pow_zero,eulerPolynomialWeight,Polynomial.coeff_one_zero,h1,h2,mul_zero,add_zero,hε.1,hzero,hη1,one_mul]
  | succ k ih =>
    rw [pow_succ,eulerPolynomialWeight_mul ψ ε η hε hη hzero hadd d _ _ (hp.pow k) hp,
      ih,pow_succ]

/-- The irreducible-power divisor condition is exactly a bound
on the multiplicity in the normalized monic factorization. -/
theorem monic_irred_pow_dvd_iff (p q : K[X]) (hp : p.Monic)
    (hi : Irreducible p) (hq : q.Monic) (k : ℕ) :
    p^k ∣ q ↔ k≤(normalizedFactors q).count p := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    hi.normalizedFactors_pow,hp.normalize_eq_self,Multiset.le_iff_count]
  constructor
  · intro h
    simpa using h p
  · intro h a
    by_cases ha : a=p
    · subst a
      simpa using h
    · simp [Multiset.count_replicate,ha,Ne.symm ha]

/-- The sum of the degrees of the actual monic irreducible
factors, with multiplicity, is the degree of the polynomial. -/
theorem monic_factor_degree_sum (q : K[X]) (hq : q.Monic) :
    ((normalizedFactors q).map Polynomial.natDegree).sum=q.natDegree := by
  classical
  have he := prod_normalizedFactors_eq hq.ne_zero
  rw [hq.normalize_eq_self] at he
  have hm : ∀ p ∈ normalizedFactors q, p.Monic := fun p hp =>
    ((Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hp).2.1
  have hd := Polynomial.natDegree_multiset_prod_of_monic (normalizedFactors q) hm
  rw [he] at hd
  exact hd.symm

/-- Count a multiset sum over any finite set containing its
support. This avoids choosing or ordering irreducible factors. -/
theorem multiset_degree_count_sum (m : Multiset K[X]) (S : Finset K[X])
    (hs : ∀ p ∈ m, p∈S) :
    (∑ p ∈ S, m.count p*p.natDegree)=(m.map Polynomial.natDegree).sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hm : ∀ p ∈ m, p∈S := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    simp only [Multiset.map_cons,Multiset.sum_cons]
    simp_rw [Multiset.count_cons,add_mul,Finset.sum_add_distrib]
    rw [ih hm]
    have he : (∑ p ∈ S, (if p=a then 1 else 0)*p.natDegree)=a.natDegree := by
      simp [ite_mul,ha]
    rw [he,add_comm]

/-- Each factor of a monic degree-n polynomial lies in the
finite irreducible set of degrees at most n. -/
theorem monic_factor_mem_irredSet (q : K[X]) (hq : q.Monic) (p : K[X])
    (hp : p∈normalizedFactors q) :
    p∈monicIrredSet q.natDegree := by
  classical
  obtain ⟨hi,hm,hd⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hp
  obtain ⟨r,hr⟩ := hd
  have hrm : r.Monic := hm.of_mul_monic_left (hr ▸ hq)
  have he := hm.natDegree_mul hrm
  rw [← hr] at he
  exact (mem_monicIrredSet _ _).mpr ⟨hm,by omega,hi⟩

theorem monic_factor_count_degree (q : K[X]) (hq : q.Monic) :
    (∑ p ∈ (monicIrredSet q.natDegree : Finset K[X]),
      (normalizedFactors q).count p*p.natDegree)=q.natDegree := by
  rw [multiset_degree_count_sum _ _ (fun p hp => monic_factor_mem_irredSet q hq p hp),
    monic_factor_degree_sum q hq]

end EulerDivisors
end ApnRigidity
