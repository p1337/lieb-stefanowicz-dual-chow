import ReviewInterlacing
import ReviewMatroid

/-! The conditional interlacing obstruction for the two actual dual Chow
polynomials of a finite simple rank-five matroid. -/
noncomputable section
namespace ReviewConclusion

open CaioloFerroniHoster
open ReviewInterlacing

/-- Both polynomials split into distinct real roots, but between two different
augmented roots there is no root of the degree-four dual Chow polynomial,
even allowing either endpoint. -/
theorem exists_obstruction :
    ∃ (k K : Type) (_ : Field k) (_ : Field K) (_ : Fintype k) (_ : Fintype K)
      (_ : Algebra k K) (M : Matroid (Point k (K × K) K)), DeletionChain.RankFiveSimple M ∧
        (matroidDualChow M).natDegree = 4 ∧ (matroidDualAugmented M).natDegree = 5 ∧
        Obstruction (matroidDualChow M) (matroidDualAugmented M) := by
  obtain ⟨k,K,fieldk,fieldK,ftk,ftK,alg,M,simple,ph,pf⟩ := ReviewMatroid.exists_neighbor
  let := fieldk
  let := fieldK
  let := ftk
  let := ftK
  let := alg
  refine ⟨k,K,fieldk,fieldK,ftk,ftK,alg,M,simple,?_⟩
  rw [ph, pf, coefficients.1, coefficients.2]
  have hp : MixedCertificate.positiveCoefficients gammaH := by norm_num [MixedCertificate.positiveCoefficients, gammaH]
  have fp : MixedCertificate.positiveCoefficients gammaF := by norm_num [MixedCertificate.positiveCoefficients, gammaF]
  have loc := RootLocations.located gammaH gammaF hp fp
  exact ⟨loc.2.2.1, loc.2.2.2, numeric_obstruction⟩

#print axioms exists_obstruction
end ReviewConclusion
end
