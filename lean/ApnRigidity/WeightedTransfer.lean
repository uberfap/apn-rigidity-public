import ApnRigidity.Fibres
import Mathlib.Data.Complex.Basic

namespace ApnRigidity

section WeightedTransfer
variable {K : Type*} [Field K] [CharP K 2]

/-- Character transfer from the line-product identity. This uses precisely
the multiplicative law and the cube law on nonzero inputs, with no
assumption about the value of any complete character sum. -/
theorem character_line_transfer (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (a q y l n Y : K) (hq : q=a^2) (hq0 : q ≠ 0) (hn0 : n ≠ 0)
    (hline : y^2*l=n^3) (hpair : l*Y=q^3) :
    χ (q*Y)=(χ (y*a))^2 := by
  have hp : (χ y)^2*χ l=1 := calc
    _ = χ (y^2*l) := by rw [hmul (y^2) l, pow_two y, hmul y y, pow_two (χ y)]
    _ = χ (n^3) := by rw [hline]
    _ = 1 := hcube n hn0
  have hr : χ l*χ Y=1 := calc
    _ = χ (l*Y) := (hmul l Y).symm
    _ = χ (q^3) := by rw [hpair]
    _ = 1 := hcube q hq0
  have hl : χ l ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hp
    exact zero_ne_one hp
  have hz : χ l*(χ Y-(χ y)^2)=0 := by
    linear_combination hr - hp
  have hχY : χ Y=(χ y)^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hl)
  rw [hmul q Y, hq, hχY, hmul y a, pow_two a, hmul a a]
  ring

/-- The pointwise weight identity on the ordinary source domain of §84.2.
Here all the required nonvanishing conditions on the source and image
are derived from their defining equations. -/
theorem doubling_character_transfer (χ : K → ℂ)
    (hmul : ∀ a b, χ (a*b)=χ a*χ b)
    (hcube : ∀ a, a ≠ 0 → χ (a^3)=1)
    (γ w y m n q Y : K)
    (hγ : γ ≠ 0) (hw : w ≠ 0) (hw1 : w ≠ 1) (hwγ : w ≠ γ)
    (hc : y^2+γ*(w+1)*y=w^3)
    (hm : γ*(w+1)*m=w^2+γ*y)
    (hn : n=y+m*w)
    (hq : q=m^2+γ*m)
    (hY : Y=m*q+n+γ*(q+1)) :
    χ (q*Y)=(χ (y*(w*(w+γ)/(γ*(w+1)))))^2 := by
  have h₂ : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hδ : γ*(w+1) ≠ 0 := mul_ne_zero hγ (add_one_ne_zero_charTwo hw1)
  have hplus : w+γ ≠ 0 := by
    intro h
    apply hwγ
    linear_combination h - γ*h₂
  have hcoord := doubling_coordinate γ w y m q hc hm hq
  have hq0 : q ≠ 0 := by
    intro h
    have hz : (w*(w+γ))^2=0 := by simpa [h] using hcoord.symm
    exact (pow_ne_zero 2 (mul_ne_zero hw hplus)) hz
  have hqa : q=(w*(w+γ)/(γ*(w+1)))^2 := by
    rw [div_pow]
    exact (eq_div_iff (pow_ne_zero 2 hδ)).mpr hcoord
  have hy0 : y ≠ 0 := by
    intro h
    have hz : w^3=0 := by simpa [h] using hc.symm
    exact (pow_ne_zero 3 hw) hz
  have hline := doubling_line_product γ w y m n q hc hm hn hq
  have hn0 : n ≠ 0 := by
    intro h
    have hz : y^2*(m*q)=0 := by simpa [h] using hline
    have hmq := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hy0)
    have hm0 := (mul_eq_zero.mp hmq).resolve_right hq0
    exact hy0 (by simpa [h,hm0] using hn.symm)
  have hi := doubling_image_curve γ w y m n q Y hc hm hn hq hY
  have hp : (m*q+n)*Y=q^3 := by
    linear_combination hi - Y*hY - (γ*(q+1)*Y)*h₂
  exact character_line_transfer χ hmul hcube _ q y (m*q+n) n Y hqa hq0 hn0 hline hp

end WeightedTransfer
end ApnRigidity
