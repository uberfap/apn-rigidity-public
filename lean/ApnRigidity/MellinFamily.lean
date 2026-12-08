import ApnRigidity.SelfDualFourier

open scoped BigOperators Classical

namespace ApnRigidity

section MellinData
variable {K I : Type*} [Field K] [CharP K 2] [Fintype K] [Fintype I]

/-- Character orthogonality data for the full multiplicative
character family. These are standard character laws, not any
moment evaluation or axis conjecture. -/
structure MellinFamily (η ηi : I → K → ℂ) (e : I) : Prop where
  inverse : ∀ r, IsInverseCharacterPair (η r) (ηi r)
  orth : ∀ a b : K, a≠0 → b≠0 →
    (∑ r : I, η r a*ηi r b)=if a=b then (Fintype.card K : ℂ)-1 else 0
  trivial : ∀ a : K, a≠0 → η e a=1
  trivialInv : ∀ a : K, a≠0 → ηi e a=1
  sumZero : ∀ r, r≠e → (∑ a : K, η r a)=0
  sumInvZero : ∀ r, r≠e → (∑ a : K, ηi r a)=0

end MellinData
end ApnRigidity
