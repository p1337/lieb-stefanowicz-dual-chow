import MixedRootCriterion
import Mathlib.Tactic.ComputeDegree

/-! Location of all possible real roots and the fixed augmented root. -/
noncomputable section
namespace RootLocations
open Polynomial MixedRootCriterion MixedCertificate

def Located (P Q : ℝ[X]) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 < P.eval x ∧ 0 < Q.eval x) ∧ Q.eval (-1) = 0 ∧
    P.natDegree = 4 ∧ Q.natDegree = 5

private theorem pos_eval (g : ℤ × ℤ × ℤ) (hg : positiveCoefficients g) (x : ℝ) (hx : 0 ≤ x) :
    0 < (H g).eval x := by
  obtain ⟨ha,hb,hc⟩ := hg
  simp only [H, quartic, eval_add, eval_mul, eval_C, eval_pow, eval_one, eval_X]
  positivity

private theorem degH (g : ℤ × ℤ × ℤ) (hg : positiveCoefficients g) : (H g).natDegree = 4 := by
  have ha : (g.1 : ℝ) ≠ 0 := by exact_mod_cast hg.1.ne'
  unfold H quartic
  compute_degree <;> aesop

theorem located (g h : ℤ × ℤ × ℤ) (hg : positiveCoefficients g)
    (hh : positiveCoefficients h) : Located (H g) (F h) := by
  constructor
  · intro x hx
    refine ⟨pos_eval g hg x hx, ?_⟩
    simpa [F] using mul_pos (show 0 < 1+x by linarith) (pos_eval h hh x hx)
  · have hd := degH h hh
    have hn : H h ≠ 0 := by intro he; simp [he] at hd
    have hx : (1+X : ℝ[X]) ≠ 0 := by
      rw [add_comm]; exact (monic_X_add_C (1 : ℝ)).ne_zero
    refine ⟨by simp [F], degH g hg, ?_⟩
    rw [F, natDegree_mul hx hn, hd, add_comm (1 : ℝ[X])]
    simp

#print axioms located
end RootLocations
end
