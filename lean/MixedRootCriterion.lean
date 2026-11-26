import MixedCertificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
Algebraic part of the three-deletion certificate. The polynomials used below
are built from the flag-derived integer triples in MixedCertificate.lean.
Their identification as polynomials of the specified matroid minors is
proved in the accompanying note.
-/
noncomputable section
open Polynomial

namespace MixedRootCriterion
open MixedCertificate

def quartic (a b c : ℝ) : ℝ[X] :=
  C a * (1 + X)^4 + C b * X * (1 + X)^2 + C c * X^2

private theorem quadratic_splits {u : ℝ} (hu : 0 < u) :
    ((1 + X : ℝ[X])^2 + C u * X).Splits := by
  let s := Real.sqrt ((u+2)^2-4)
  have hs : s^2 = (u+2)^2-4 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
  let h := (u+2+s)/2
  let k := (u+2-s)/2
  have he : ((1 + X : ℝ[X])^2 + C u * X) = (X+C h)*(X+C k) := by
    apply Polynomial.funext
    intro x
    simp [h, k]
    nlinarith [hs]
  rw [he]
  exact (Splits.X_add_C _).mul (Splits.X_add_C _)

private theorem quartic_splits {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < b^2-4*a*c) : (quartic a b c).Splits := by
  let s := Real.sqrt (b^2-4*a*c)
  have hs : s^2 = b^2-4*a*c := Real.sq_sqrt hd.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsb : s < b := by nlinarith [mul_pos ha hc]
  let u := (b+s)/(2*a)
  let v := (b-s)/(2*a)
  have hu : 0 < u := div_pos (by linarith) (by linarith)
  have hv : 0 < v := div_pos (by linarith) (by linarith)
  have he1 : a * (u+v) = b := by dsimp [u,v]; field_simp; ring
  have he2 : a * (u*v) = c := by dsimp [u,v]; field_simp; nlinarith [hs]
  have hfac : quartic a b c = C a *
      (((1+X)^2 + C u*X) * ((1+X)^2 + C v*X)) := by
    apply Polynomial.funext
    intro x
    simp [quartic]
    calc
      _ = a * (1+x)^4 + (a*(u+v))*x*(1+x)^2 + (a*(u*v))*x^2 := by rw [he1,he2]
      _ = _ := by ring
  rw [hfac]
  exact (Splits.C a).mul ((quadratic_splits hu).mul (quadratic_splits hv))

private theorem quartic_nonsplits {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : b^2-4*a*c < 0) : ¬(quartic a b c).Splits := by
  have pos (x : ℝ) : 0 < (quartic a b c).eval x := by
    simp only [quartic, eval_add, eval_mul, eval_pow, eval_C, eval_one, eval_X]
    by_cases hx : x = 0
    · simpa [hx]
    have hp := mul_pos (show 0 < 4*a*c-b^2 by linarith) (sq_pos_of_ne_zero hx)
    have hid : (2*a*(1+x)^2+b*x)^2 + (4*a*c-b^2)*x^2 =
        (4*a)*(a*(1+x)^4 + b*x*(1+x)^2 + c*x^2) := by ring
    have ht := add_pos_of_nonneg_of_pos (sq_nonneg (2*a*(1+x)^2+b*x)) hp
    rw [hid] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  have hdg : (quartic a b c).degree ≠ 0 := by
    intro h
    have hconst := degree_le_zero_iff.mp h.le
    have e0 := congrArg (fun p : ℝ[X] => p.eval 0) hconst
    have e1 := congrArg (fun p : ℝ[X] => p.eval 1) hconst
    simp only [eval_C] at e0 e1
    rw [← e0] at e1
    norm_num [quartic] at e1
    linarith
  intro hs
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero hdg
  exact (pos x).ne' hx

def H (g : Int × Int × Int) : ℝ[X] := quartic g.1 g.2.1 g.2.2
def F (g : Int × Int × Int) : ℝ[X] := (1+X)*H g

theorem split_of_positive {g : Int × Int × Int} (hp : positiveCoefficients g)
    (hd : 0 < disc g) : (H g).Splits := by
  obtain ⟨ha,hb,hc⟩ := hp
  apply quartic_splits
  all_goals first | exact_mod_cast ha | exact_mod_cast hb | exact_mod_cast hc | exact_mod_cast hd

theorem nonsplit_of_negative {g : Int × Int × Int} (hp : positiveCoefficients g)
    (hd : disc g < 0) : ¬(H g).Splits := by
  obtain ⟨ha,hb,hc⟩ := hp
  apply quartic_nonsplits
  all_goals first | exact_mod_cast ha | exact_mod_cast hb | exact_mod_cast hc | exact_mod_cast hd

private theorem augmented_iff (g : Int × Int × Int) : (F g).Splits ↔ (H g).Splits := by
  unfold F
  have e : (1+X : ℝ[X]) = X + C 1 := by simp [add_comm]
  rw [e]
  exact splits_mul_iff_right (monic_X_add_C (1 : ℝ)).ne_zero (Splits.X_add_C _)

theorem deletionChain :
    (H (triple markersFirst blocksBefore 3)).Splits ∧
    (F (triple markersFirst blocksBefore 4)).Splits ∧
    ¬(H (triple markersBefore blocksBefore 3)).Splits ∧
    (F (triple markersBefore blocksBefore 4)).Splits ∧
    (H (triple markersAfter blocksAfter 3)).Splits ∧
    ¬(F (triple markersAfter blocksAfter 4)).Splits ∧
    ¬(H (triple markersLast blocksAfter 3)).Splits ∧
    ¬(F (triple markersLast blocksAfter 4)).Splits := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := allCoefficientsPositive
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8⟩ := signs
  simp only [augmented_iff]
  exact ⟨split_of_positive p1 d1, split_of_positive p2 d2,
    nonsplit_of_negative p3 d3, split_of_positive p4 d4,
    split_of_positive p5 d5, nonsplit_of_negative p6 d6,
    nonsplit_of_negative p7 d7, nonsplit_of_negative p8 d8⟩

#print axioms deletionChain
end MixedRootCriterion
