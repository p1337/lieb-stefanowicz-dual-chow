import MixedRootCriterion
import Mathlib.FieldTheory.Separable

/-! An exact Bézout identity certifies simple roots over every extension of ℝ.
The identity is verified by polynomial normalization for arbitrary coefficients. -/
noncomputable section
namespace MixedMultiplicity
open Polynomial MixedRootCriterion MixedCertificate

private theorem coprime_of_constant {f g u v : ℝ[X]} {d : ℝ}
    (h : u*f + v*g = C d) (hd : d ≠ 0) : IsCoprime f g := by
  refine ⟨C d⁻¹ * u, C d⁻¹ * v, ?_⟩
  calc
    _ = C d⁻¹ * (u*f + v*g) := by ring
    _ = 1 := by rw [h, ← C_mul, inv_mul_cancel₀ hd, C_1]

theorem quartic_separable {a b c : ℝ} (hc : c ≠ 0) (hd : b^2-4*a*c ≠ 0)
    (hp : 16*a+4*b+c ≠ 0) : (quartic a b c).Separable := by
  let k := 4*a*b + 14*a*c + b^2 + 4*b*c + c^2
  let u : ℝ[X] :=
    C (-32*a^2*b-272*a^2*c-16*a*b^2-200*a*b*c-80*a*c^2-2*b^3-33*b^2*c-24*b*c^2-4*c^3)
    + C (-2*(4*a+b)*(8*a*b+40*a*c+3*b^2+12*b*c+3*c^2))*X
    + C (-8*a*k)*X^2
  let v : ℝ[X] :=
    C ((4*a+b)*(2*a*b+17*a*c+4*b*c+c^2))
    + C (24*a^2*b+148*a^2*c+14*a*b^2+104*a*b*c+40*a*c^2+2*b^3+17*b^2*c+12*b*c^2+2*c^3)*X
    + C ((4*a+b)*(6*a*b+27*a*c+2*b^2+8*b*c+2*c^2))*X^2
    + C (2*a*k)*X^3
  apply coprime_of_constant (u := u) (v := v) (d := c*(b^2-4*a*c)*(16*a+4*b+c)) _ (mul_ne_zero (mul_ne_zero hc hd) hp)
  apply Polynomial.funext
  intro x
  simp [u, v, k, quartic, derivative_add, derivative_mul, derivative_pow]
  ring

theorem augmented_separable {a b c : ℝ} (hc : c ≠ 0) (hd : b^2-4*a*c ≠ 0)
    (hp : 16*a+4*b+c ≠ 0) : ((1+X)*quartic a b c).Separable := by
  have hlin : (1+X : ℝ[X]).Separable := by
    simpa [add_comm] using separable_X_add_C (1 : ℝ)
  refine hlin.mul (quartic_separable hc hd hp) ?_
  apply coprime_of_constant (u := -(C a*(1+X)^3 + C b*X*(1+X) + C c*(X-1))) (v := 1) (d := c) _ hc
  apply Polynomial.funext
  intro x
  simp [quartic]
  ring

theorem both_separable {g : Int × Int × Int} (hp : positiveCoefficients g) (hd : disc g ≠ 0) :
    (H g).Separable ∧ (F g).Separable := by
  obtain ⟨ha,hb,hc⟩ := hp
  have hc' : (g.2.2 : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (g.2.1 : ℝ)^2 - 4*(g.1 : ℝ)*(g.2.2 : ℝ) ≠ 0 := by
    change g.2.1^2 - 4*g.1*g.2.2 ≠ 0 at hd
    exact_mod_cast hd
  have hpos : 0 < 16*(g.1 : ℝ)+4*(g.2.1 : ℝ)+(g.2.2 : ℝ) := by
    exact_mod_cast (show 0 < 16*g.1+4*g.2.1+g.2.2 by omega)
  exact ⟨quartic_separable hc' hd' hpos.ne', augmented_separable hc' hd' hpos.ne'⟩

theorem chain_separable :
    (H (triple markersFirst blocksBefore 3)).Separable ∧
    (F (triple markersFirst blocksBefore 4)).Separable ∧
    (H (triple markersBefore blocksBefore 3)).Separable ∧
    (F (triple markersBefore blocksBefore 4)).Separable ∧
    (H (triple markersAfter blocksAfter 3)).Separable ∧
    (F (triple markersAfter blocksAfter 4)).Separable ∧
    (H (triple markersLast blocksAfter 3)).Separable ∧
    (F (triple markersLast blocksAfter 4)).Separable := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := allCoefficientsPositive
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := signs
  exact ⟨(both_separable p1 h1.ne').1, (both_separable p2 h2.ne').2,
    (both_separable p3 h3.ne).1, (both_separable p4 h4.ne').2,
    (both_separable p5 h5.ne').1, (both_separable p6 h6.ne).2,
    (both_separable p7 h7.ne).1, (both_separable p8 h8.ne).2⟩

#print axioms chain_separable
end MixedMultiplicity
end
