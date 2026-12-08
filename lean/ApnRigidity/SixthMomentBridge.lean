import ApnRigidity.SixthMoment
import ApnRigidity.SixthParameters

open scoped BigOperators Classical

namespace ApnRigidity
section SixthMomentBridge
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

/-- Exact separation of the two splitting signs, including the
inseparable a=0 and a+t+1=0 fibres. -/
theorem sixthMomentFiber_signs (χ ψ : K → ℂ)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hn : ∃ t, ψ t≠1) (k : K) :
    sixthMomentFiber χ k=sixthConstant χ k+sixthSingleLeft χ ψ k+
      sixthSingleRight χ ψ k+sixthDouble χ ψ k := by
  classical
  unfold sixthMomentFiber sixthConstant sixthSingleLeft sixthSingleRight sixthDouble
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [quadratic_card_one_add_sign ψ hzero hadd hsquare hn,
    quadratic_card_one_add_sign ψ hzero hadd hsquare hn,
    sixthPhase_fiber a t b k (Finset.mem_filter.mp ht).2]
  unfold sixthB sixthC
  ring


theorem sixthMomentFiber_value (χ ψ : K → ℂ)
    (hχ0 : χ 0=0) (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a≠0 → χ (a^3)=1)
    (hn : ∃ c : K, c≠0 ∧ χ c≠1)
    (hzero : ψ 0=1) (hadd : ∀ a b, ψ (a+b)=ψ a*ψ b)
    (hsquare : ∀ x, ψ (x^2)=ψ x) (hψn : ∃ t, ψ t≠1)
    (k : K) (hk : k≠0) :
    sixthMomentFiber χ k=2*(gaussSumK χ ψ-1)+
      3*(Fintype.card K : ℂ)*χ (1+k)*kernelJ χ k+sixthG χ ψ k := by
  rw [sixthMomentFiber_signs χ ψ hzero hadd hsquare hψn,
    sixthConstant_zero χ hχ0 hmul hn,
    sixthSingleLeft_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn,
    sixthSingleRight_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn k hk,
    sixthDouble_value χ ψ hχ0 hmul hcube hn hzero hadd hsquare hψn k hk]
  ring


end SixthMomentBridge
end ApnRigidity
