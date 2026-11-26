import ReviewConclusion

/-! Both degree-five polynomials split over the reals, while their arithmetic
mean for the same finite simple rank-five matroid has only the simple root −1. -/
noncomputable section
namespace MidpointCollapse
open Polynomial MixedRootCriterion MixedCertificate ReviewInterlacing CaioloFerroniHoster

def twiceGamma : ℤ × ℤ × ℤ :=
  (gammaH.1 + gammaF.1, gammaH.2.1 + gammaF.2.1, gammaH.2.2 + gammaF.2.2)

def meanPoly (p q : ℝ[X]) : ℝ[X] := C (1/2 : ℝ) * (p+q)

def Collapse (p q : ℝ[X]) : Prop :=
  p.natDegree = 5 ∧ q.natDegree = 5 ∧ p.Splits ∧ q.Splits ∧ p.Separable ∧ q.Separable ∧
    (meanPoly p q).natDegree = 5 ∧ (meanPoly p q).roots = {-1}

theorem numeric_collapse : Collapse (F gammaH) (F gammaF) := by
  have ph : positiveCoefficients gammaH := by unfold positiveCoefficients; decide
  have pf : positiveCoefficients gammaF := by unfold positiveCoefficients; decide
  have dh : 0 < disc gammaH := by decide
  have ps : positiveCoefficients twiceGamma := by unfold positiveCoefficients; decide
  have ds : disc twiceGamma < 0 := by decide
  have hn := (RootLocations.located gammaH gammaH ph ph).2.2.2
  have fn := (RootLocations.located gammaF gammaF pf pf).2.2.2
  have sn := (RootLocations.located twiceGamma twiceGamma ps ps).2.2.2
  have hs : (F gammaH).Splits := by
    have lin : (1 + X : ℝ[X]).Splits := by simpa [add_comm] using (Splits.X_add_C (1 : ℝ))
    exact lin.mul (split_of_positive ph dh)
  have he : F gammaH + F gammaF = F twiceGamma := by
    apply Polynomial.funext
    intro t
    simp only [F, H, quartic, twiceGamma, eval_add, eval_mul, eval_one, eval_X, eval_C,
      eval_pow, Int.cast_add]
    ring
  have half : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine ⟨hn,fn,hs,numeric_obstruction.2.1,(MixedMultiplicity.both_separable ph dh.ne').2,
    numeric_obstruction.2.2.2.1, ?_, ?_⟩
  · rw [meanPoly, he, natDegree_C_mul half]; exact sn
  · rw [meanPoly, he, roots_C_mul _ half]
    exact MixedRootCounts.augmentedRootsOfNegative ps ds

/-- A statement about the actual dual Chow polynomials of a matroid. -/
theorem exists_collapse :
    ∃ (k K : Type) (_ : Field k) (_ : Field K) (_ : Fintype k) (_ : Fintype K)
      (_ : Algebra k K) (M : Matroid (Point k (K × K) K)),
      DeletionChain.RankFiveSimple M ∧
      Collapse ((1 + X) * matroidDualChow M) (matroidDualAugmented M) := by
  obtain ⟨k,K,fieldk,fieldK,ftk,ftK,alg,M,simple,ph,pf⟩ := ReviewMatroid.exists_neighbor
  let := fieldk
  let := fieldK
  let := ftk
  let := ftK
  let := alg
  refine ⟨k,K,fieldk,fieldK,ftk,ftK,alg,M,simple,?_⟩
  rw [ph,pf, coefficients.1,coefficients.2]
  exact numeric_collapse

#print axioms exists_collapse
end MidpointCollapse
end
