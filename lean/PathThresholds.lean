import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! Coefficient-space realization by a four-vertex path with nonnegative
edge matching weights. The product in the constant term uses the two
disjoint outer edges. -/
noncomputable section
namespace PathThresholds

open Polynomial

/-- The matching polynomial for path edges with matching weights a,b,d. -/
def pathPolynomial (a b d : ℝ) : ℝ[X] :=
  X ^ 4 - C (a+b+d) * X ^ 2 + C (a*d)

/-- Normalized target polynomial. -/
def target (c : ℝ) : ℝ[X] :=
  X ^ 4 - C 3 * X ^ 2 + C (1+c^2)

/-- The target coefficients determine exactly the sum and the outer product. -/
theorem coefficients_iff (a b d c : ℝ) :
    pathPolynomial a b d = target c ↔ a+b+d=3 ∧ a*d=1+c^2 := by
  constructor
  · intro e
    have h0 := congrArg (fun p : ℝ[X] => p.eval 0) e
    have h1 := congrArg (fun p : ℝ[X] => p.eval 1) e
    simp [pathPolynomial,target] at h0 h1
    exact ⟨by linarith, h0⟩
  · rintro ⟨hs,hp⟩
    simp only [pathPolynomial,target,hs,hp]

/-- An unpinned path realizes the target precisely up to c² = 5/4.
All weights here are matching weights (squared adjacency weights). -/
theorem unpinned_iff (c : ℝ) :
    (∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ pathPolynomial a b d = target c) ↔
    4*c^2 ≤ 5 := by
  constructor
  · rintro ⟨a,b,d,ha,hb,hd,eqn⟩
    obtain ⟨hs,hp⟩ := (coefficients_iff a b d c).mp eqn
    have hsum : a+d ≤ 3 := by linarith
    have hsq : (a+d)^2 ≤ 3^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 3-(a+d)) (by linarith : 0 ≤ 3+(a+d))]
    nlinarith [sq_nonneg (a-d)]
  · intro hc
    let s := Real.sqrt (1+c^2)
    have hs : s^2 = 1+c^2 := Real.sq_sqrt (by positivity)
    have sn : 0 ≤ s := Real.sqrt_nonneg _
    have limit : 0 ≤ 3-2*s := by nlinarith
    exact ⟨s,3-2*s,s,sn,limit,sn,(coefficients_iff _ _ _ _).mpr ⟨by ring, by nlinarith⟩⟩

/-- With the first outer weight fixed, the other two weights are unique. -/
theorem pinned_weights (b d c : ℝ) :
    pathPolynomial 2 b d = target c ↔ b=(1-c^2)/2 ∧ d=(1+c^2)/2 := by
  rw [coefficients_iff]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem pinned_iff (c : ℝ) :
    (∃ b d : ℝ, 0 ≤ b ∧ 0 ≤ d ∧ pathPolynomial 2 b d = target c) ↔ c^2 ≤ 1 := by
  constructor
  · rintro ⟨b,d,hb,_,e⟩
    have h := ((pinned_weights b d c).mp e).1
    linarith
  · intro hc
    exact ⟨(1-c^2)/2,(1+c^2)/2,by linarith,by positivity,(pinned_weights _ _ _).mpr ⟨rfl,rfl⟩⟩

#print axioms unpinned_iff
#print axioms pinned_weights
#print axioms pinned_iff
end PathThresholds
end
