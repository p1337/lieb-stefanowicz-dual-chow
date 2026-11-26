import Mathlib.Tactic

/-! The normalized determinant identity and inequality for rank-four
matroids with constant line size. The incidence hypotheses in this arithmetic
lemma are proved by counting in the accompanying note. -/
namespace RankFourEqualLines

/-- n counts points, k is the common line size, h counts planes, T sums
their point counts, and U sums t*(t-1) over the plane sizes t. -/
theorem positive_determinant (n k h T U : ℝ) (hk : 2 ≤ k) (hn : k < n)
    (hh : 0 ≤ h) (point_inc : 3*n ≤ T) (plane_inc : 3*h ≤ T)
    (pair_bound : U ≤ n*(T-h)) :
    let L := n*(n-1)/(k*(k-1))
    let J := U/(k*(k-1))
    let E := (k-1)*L-n+1
    let D := L-1
    let A := (k-1)*J-T+h-E
    let B := T+J-2*h-n-L+2
    0 < B*E-A*D := by
  dsimp only
  let L := n*(n-1)/(k*(k-1))
  let J := U/(k*(k-1))
  let E := (k-1)*L-n+1
  let D := L-1
  let A := (k-1)*J-T+h-E
  let B := T+J-2*h-n-L+2
  change 0 < B*E-A*D
  have k0 : k ≠ 0 := by linarith
  have k1 : k-1 ≠ 0 := by linarith
  have kpos : 0 < k*(k-1) := mul_pos (by linarith) (by linarith)
  have eqn : k*(k-1)*(B*E-A*D) = (n-k) *
      ((n*(T-h)-U) + (k-1)*(n*(T-2*h-n) + h + 2*n-1)) := by
    dsimp [A,B,D,E,L,J]
    field_simp
    ring
  have hstep : 0 ≤ T-2*h-n := by linarith
  have hprod : 0 ≤ n*(T-2*h-n) := mul_nonneg (by linarith) hstep
  have pos : 0 < n*(T-2*h-n) + h + 2*n-1 := by linarith
  have rest : 0 < (n*(T-h)-U) + (k-1)*(n*(T-2*h-n)+h+2*n-1) :=
    add_pos_of_nonneg_of_pos (by linarith) (mul_pos (by linarith) pos)
  exact pos_of_mul_pos_right (eqn.trans_gt (mul_pos (sub_pos.mpr hn) rest)) kpos.le

#print axioms positive_determinant
end RankFourEqualLines
