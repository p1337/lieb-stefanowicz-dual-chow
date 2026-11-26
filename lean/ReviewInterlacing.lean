import RootMultiplicity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! Exact sign and real-root certificate for one fewer coalesced block
than the supplied mixed-profile example at m = 72616. -/
noncomputable section
namespace ReviewInterlacing
open Polynomial MixedCertificate MixedRootCriterion

abbrev gammaH : ℤ × ℤ × ℤ :=
  (1351219159341831706537664787, 599385730445541346687396157, 66470204218523935507278269)
abbrev gammaF : ℤ × ℤ × ℤ :=
  (1351219159341831706537664787, 599401495381781247711536532, 66473700837969675878588775)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficients :
    triple 72616 42184423653117790794 3 = gammaH ∧
    triple 72616 42184423653117790794 4 = gammaF := ⟨rfl, rfl⟩

/-- Both polynomials split into distinct real linear factors. Two different
roots of F enclose a closed interval which contains no root of H. This
precludes even weak interlacing for degrees four and five. -/
def Obstruction (h f : ℝ[X]) : Prop :=
  h.Splits ∧ f.Splits ∧ h.Separable ∧ f.Separable ∧
  ∃ u v : ℝ, u < v ∧ f.IsRoot u ∧ f.IsRoot v ∧
    ∀ x ∈ Set.Icc u v, ¬ h.IsRoot x

/-- A quartic evaluated at t-y with y nonnegative is strictly positive
when all its shifted coefficients are positive. Here normalization in ℚ
computes those coefficients exactly. -/
private theorem left_positive (x : ℝ) (hx : x ≤ -159473/100000) :
    0 < (H gammaH).eval x := by
  obtain ⟨y, hy, hxy⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = -159473/100000 - y :=
    ⟨-159473/100000 - x, by linarith, by ring⟩
  rw [hxy]
  simp only [H, quartic, eval_add, eval_mul, eval_pow, eval_C, eval_one, eval_X]
  push_cast
  ring_nf
  positivity

theorem numeric_obstruction : Obstruction (H gammaH) (F gammaF) := by
  have hpos : positiveCoefficients gammaH := by unfold positiveCoefficients; decide
  have fpos : positiveCoefficients gammaF := by unfold positiveCoefficients; decide
  have hd : 0 < disc gammaH := by decide
  have fd : 0 < disc gammaF := by decide
  have leading : (1 + X : ℝ[X]).Splits := by simpa [add_comm] using (Splits.X_add_C (1 : ℝ))
  refine ⟨split_of_positive hpos hd, leading.mul (split_of_positive fpos fd),
    (MixedMultiplicity.both_separable hpos hd.ne').1,
    (MixedMultiplicity.both_separable fpos fd.ne').2, ?_⟩
  let a : ℝ := -1595/1000
  let b : ℝ := -15947385/10000000
  let c : ℝ := -15947375/10000000
  let d : ℝ := -159473/100000
  have sa : (F gammaF).eval a < 0 := by norm_num [a, F, H, quartic, gammaF]
  have sb : 0 < (F gammaF).eval b := by norm_num [b, F, H, quartic, gammaF]
  have sc : 0 < (F gammaF).eval c := by norm_num [c, F, H, quartic, gammaF]
  have sd : (F gammaF).eval d < 0 := by norm_num [d, F, H, quartic, gammaF]
  obtain ⟨u,hu,fu⟩ := intermediate_value_Icc (show a ≤ b by norm_num [a,b])
    (F gammaF).continuous.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨sa.le,sb.le⟩)
  obtain ⟨v,hv,fv⟩ := intermediate_value_Icc' (show c ≤ d by norm_num [c,d])
    (F gammaF).continuous.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨sd.le,sc.le⟩)
  refine ⟨u,v,lt_of_le_of_lt hu.2 (lt_of_lt_of_le (show b < c by norm_num [b,c]) hv.1),
    fu,fv,?_⟩
  intro x hx
  exact (left_positive x (hx.2.trans hv.2)).ne'

#print axioms numeric_obstruction
end ReviewInterlacing
end
