import MixedRootCriterion
import Conjectures.CaioloFerroniHosterCertificate
import Mathlib.Tactic.ComputeDegree

/-! Counts of real roots of the flag polynomials, with multiplicity. -/
noncomputable section
namespace MixedRootCounts

open MixedCertificate MixedRootCriterion Polynomial

private theorem H_degree {g : ℤ × ℤ × ℤ} (ha : 0 < g.1) : (H g).natDegree = 4 := by
  unfold H quartic
  compute_degree!
  exact ha.ne'

private theorem H_ne {g : ℤ × ℤ × ℤ} (ha : 0 < g.1) : H g ≠ 0 := by
  intro h
  have hd := H_degree ha
  simp [h] at hd

private theorem linear_eq : (1+X : ℝ[X]) = X + C 1 := by simp [add_comm]

private theorem card_augmented {g : ℤ × ℤ × ℤ} (ha : 0 < g.1) :
    (F g).roots.card = 1 + (H g).roots.card := by
  unfold F
  rw [linear_eq, roots_mul (mul_ne_zero (monic_X_add_C (1:ℝ)).ne_zero (H_ne ha)),
      Multiset.card_add, roots_X_add_C, Multiset.card_singleton]

theorem emptyRootsOfNegative {g : ℤ × ℤ × ℤ} (hp : positiveCoefficients g)
    (hd : disc g < 0) : (H g).roots = 0 := by
  have hc : 0 < (g.2.2 : ℝ) := by exact_mod_cast hp.2.2
  have hneg : (g.2.1 : ℝ)^2 - 4*(g.1 : ℝ)*(g.2.2 : ℝ) < 0 := by exact_mod_cast hd
  have positive (x : ℝ) : 0 < (H g).eval x := by
    simp only [H, quartic, eval_add, eval_mul, eval_C, eval_one, eval_X, eval_pow]
    exact CaioloFerroniHoster.positive_gamma_quartic hc (by linarith) x
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  exact (positive x).ne' ((mem_roots (H_ne hp.1)).1 hx)

theorem augmentedRootsOfNegative {g : ℤ × ℤ × ℤ} (hp : positiveCoefficients g)
    (hd : disc g < 0) : (F g).roots = {-1} := by
  unfold F
  rw [linear_eq, roots_mul (mul_ne_zero (monic_X_add_C (1:ℝ)).ne_zero (H_ne hp.1)),
    roots_X_add_C, emptyRootsOfNegative hp hd, add_zero]

private theorem cardHPositive {g : ℤ × ℤ × ℤ} (hp : positiveCoefficients g)
    (hd : 0 < disc g) : (H g).roots.card = 4 :=
  (split_of_positive hp hd).natDegree_eq_card_roots.symm.trans (H_degree hp.1)

private theorem cardFPositive {g : ℤ × ℤ × ℤ} (hp : positiveCoefficients g)
    (hd : 0 < disc g) : (F g).roots.card = 5 := by
  rw [card_augmented hp.1, cardHPositive hp hd]

private theorem cardHNegative {g : ℤ × ℤ × ℤ} (hp : positiveCoefficients g)
    (hd : disc g < 0) : (H g).roots.card = 0 := by
  simp [emptyRootsOfNegative hp hd]

private theorem cardFNegative {g : ℤ × ℤ × ℤ} (hp : positiveCoefficients g)
    (hd : disc g < 0) : (F g).roots.card = 1 := by
  simp [augmentedRootsOfNegative hp hd]

theorem rowCounts :
    (H (triple markersFirst blocksBefore 3)).roots.card = 4 ∧
    (F (triple markersFirst blocksBefore 4)).roots.card = 5 ∧
    (H (triple markersBefore blocksBefore 3)).roots.card = 0 ∧
    (F (triple markersBefore blocksBefore 4)).roots.card = 5 ∧
    (H (triple markersAfter blocksAfter 3)).roots.card = 4 ∧
    (F (triple markersAfter blocksAfter 4)).roots.card = 1 ∧
    (H (triple markersLast blocksAfter 3)).roots.card = 0 ∧
    (F (triple markersLast blocksAfter 4)).roots.card = 1 := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := allCoefficientsPositive
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8⟩ := signs
  exact ⟨cardHPositive p1 d1, cardFPositive p2 d2,
    cardHNegative p3 d3, cardFPositive p4 d4, cardHPositive p5 d5, cardFNegative p6 d6,
    cardHNegative p7 d7, cardFNegative p8 d8⟩

#print axioms rowCounts
end MixedRootCounts
