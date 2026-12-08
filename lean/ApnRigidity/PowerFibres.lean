import ApnRigidity.ExponentArithmetic
import ApnRigidity.Fibres
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

open scoped BigOperators Classical

namespace ApnRigidity

section PowerFibres
variable {L : Type*} [Field L] [Fintype L]

/-- Bézout applied to the exponent of an element of a finite group.
No choice of cyclic generator is necessary. -/
theorem finite_group_gcd_power {G : Type*} [Group G] [Fintype G]
    (x : G) (n : ℕ) :
    ∃ z : G, z^n=x^(Nat.gcd n (Fintype.card G)) := by
  let N := Fintype.card G
  let a := Nat.gcdA n N
  let b := Nat.gcdB n N
  refine ⟨x^a,?_⟩
  have he := Nat.gcd_eq_gcd_ab n N
  change (Nat.gcd n N : ℤ)=(n : ℤ)*a+(N : ℤ)*b at he
  have hN : x^N=1 := pow_card_eq_one
  have hh := congrArg (fun m : ℤ => x^m) he
  change x^(Nat.gcd n N : ℤ)=x^((n : ℤ)*a+(N : ℤ)*b) at hh
  rw [zpow_add,zpow_mul x (n : ℤ) a,zpow_mul x (N : ℤ) b] at hh
  simp only [zpow_natCast,hN,one_zpow,mul_one] at hh
  calc
    (x^a)^n=x^(a*(n : ℤ)) := by rw [zpow_mul,zpow_natCast]
    _=x^((n : ℤ)*a) := by rw [mul_comm a]
    _=(x^n)^a := by rw [zpow_mul,zpow_natCast]
    _=_ := hh.symm

/-- A nonzero field element is in the kernel of the nth-power map
exactly when it is in the kernel of the gcd-power map. -/
theorem field_pow_gcd_one (n : ℕ) (x : L) (hx : x ≠ 0) :
    x^n=1 ↔ x^(Nat.gcd n (Fintype.card L-1))=1 := by
  classical
  let u := Units.mk0 x hx
  have hu : ∀ m : ℕ, u^m=1 ↔ x^m=1 := by
    intro m
    constructor
    · intro h
      have hh := congrArg (fun z : Lˣ => (z : L)) h
      simpa [u] using hh
    · intro h
      apply Units.ext
      simpa [u] using h
  rw [← hu n,← hu (Nat.gcd n (Fintype.card L-1))]
  have h := pow_gcd_card_eq_one_iff (x:=u) (n:=n)
  rw [Fintype.card_units] at h
  exact h

theorem field_gcd_power_exists (n : ℕ) (x : L) (hx : x ≠ 0) :
    ∃ z : L, z^n=x^(Nat.gcd n (Fintype.card L-1)) := by
  classical
  obtain ⟨z,hz⟩ := finite_group_gcd_power (Units.mk0 x hx) n
  refine ⟨(z : L),?_⟩
  have h := congrArg (fun u : Lˣ => (u : L)) hz
  simpa [Fintype.card_units] using h

/-- Equal gcds give identical kernel conditions even at zero
when the exponents are positive. -/
theorem field_power_kernel_eq (n m : ℕ)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (hg : Nat.gcd n (Fintype.card L-1)=Nat.gcd m (Fintype.card L-1))
    (x : L) :
    x^n=1 ↔ x^m=1 := by
  by_cases hx : x=0
  · simp [hx,zero_pow hn,zero_pow hm]
  · rw [field_pow_gcd_one n x hx,field_pow_gcd_one m x hx,hg]

/-- Equal gcds also give identical power-map images, including zero. -/
theorem field_power_image_eq (n m : ℕ)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (hg : Nat.gcd n (Fintype.card L-1)=Nat.gcd m (Fintype.card L-1))
    (y : L) :
    (∃ x : L, x^n=y) ↔ ∃ x : L, x^m=y := by
  have forward : ∀ n m : ℕ, n ≠ 0 → m ≠ 0 →
      Nat.gcd n (Fintype.card L-1)=Nat.gcd m (Fintype.card L-1) →
      (∃ x : L, x^n=y) → ∃ z : L, z^m=y := by
    intro n m hn hm hg h
    obtain ⟨x,hx⟩ := h
    by_cases hx0 : x=0
    · refine ⟨0,?_⟩
      rw [← hx,hx0,zero_pow hn,zero_pow hm]
    · obtain ⟨c,hc⟩ := Nat.gcd_dvd_left n (Fintype.card L-1)
      obtain ⟨z,hz⟩ := field_gcd_power_exists m (x^c) (pow_ne_zero _ hx0)
      refine ⟨z,?_⟩
      rw [hz,← hg,← pow_mul,mul_comm c,← hc,hx]
  exact ⟨forward n m hn hm hg,forward m n hm hn hg.symm⟩

/-- Translating a nonempty fibre by one of its points identifies it
with the kernel. This is a finite bijection, not a division of counts. -/
theorem power_fibre_card_kernel (n : ℕ) (a y : L)
    (ha : a ≠ 0) (hay : a^n=y) :
    (Finset.univ.filter (fun x : L => x^n=y)).card=
      (Finset.univ.filter (fun x : L => x^n=1)).card := by
  classical
  apply Finset.card_bij (fun x _ => x/a)
  · intro x hx
    have he := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [div_pow,he,← hay,div_self (pow_ne_zero _ ha)]⟩
  · intro x hx z hz h
    have hh := congrArg (fun t : L => t*a) h
    simpa only [div_mul_cancel₀ _ ha] using hh
  · intro z hz
    have he := (Finset.mem_filter.mp hz).2
    refine ⟨z*a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · rw [mul_pow,he,one_mul,hay]
    · exact mul_div_cancel_right₀ z ha

/-- The actual fibre-cardinality theorem for arbitrary positive exponents
with identical gcd against the nonzero multiplicative group order. -/
theorem field_power_fibre_card_eq (n m : ℕ)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (hg : Nat.gcd n (Fintype.card L-1)=Nat.gcd m (Fintype.card L-1))
    (y : L) :
    (Finset.univ.filter (fun x : L => x^n=y)).card=
      (Finset.univ.filter (fun x : L => x^m=y)).card := by
  classical
  by_cases hy : y=0
  · subst y
    have he : ∀ x : L, x^n=0 ↔ x^m=0 := by
      intro x
      by_cases hx : x=0
      · simp [hx,zero_pow hn,zero_pow hm]
      · simp [pow_ne_zero n hx,pow_ne_zero m hx]
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,he]
  · by_cases h : ∃ x : L, x^n=y
    · obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := (field_power_image_eq n m hn hm hg y).mp ⟨a,ha⟩
      have ha0 : a ≠ 0 := by
        intro hz
        exact hy (by simpa [hz,zero_pow hn] using ha.symm)
      have hb0 : b ≠ 0 := by
        intro hz
        exact hy (by simpa [hz,zero_pow hm] using hb.symm)
      rw [power_fibre_card_kernel n a y ha0 ha,power_fibre_card_kernel m b y hb0 hb]
      congr 1
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,
        field_power_kernel_eq n m hn hm hg x]
    · have h' : ¬ ∃ x : L, x^m=y := fun he =>
        h ((field_power_image_eq n m hn hm hg y).mpr he)
      have h₁ : Finset.univ.filter (fun x : L => x^n=y)=∅ := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun hx => h ⟨x,hx⟩
      have h₂ : Finset.univ.filter (fun x : L => x^m=y)=∅ := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun hx => h' ⟨x,hx⟩
      rw [h₁,h₂]

theorem dobbertinExponent_ne_zero (j : ℕ) :
    dobbertinExponent (4^j) ≠ 0 := by
  have hs : 1 ≤ (4 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  rw [dobbertinExponent_expansion _ hs]
  omega

/-- Specialization to the actual Dobbertin and cubic maps on the
quintic field. The character-sum proof no longer needs fibre equality
as an independent arithmetic premise. -/
theorem dobbertin_cube_fibre_card (j : ℕ) (hj : j ≠ 0)
    (hcard : Fintype.card L=(4^j)^5) (y : L) :
    (Finset.univ.filter (fun x : L => dobbertin (4^j) x=y)).card=
      (Finset.univ.filter (fun x : L => x^3=y)).card := by
  unfold dobbertin
  apply field_power_fibre_card_eq
  · exact dobbertinExponent_ne_zero j
  · decide
  · rw [hcard,dobbertinExponent_gcd j hj]
    have h3 : 3 ∣ (4^j)^5-1 := by
      rw [← pow_mul]
      exact four_pow_three_dvd (j*5)
    exact (Nat.gcd_eq_left h3).symm

end PowerFibres
end ApnRigidity
