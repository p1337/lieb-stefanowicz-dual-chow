import DeletionChain

/-! Realization of a prescribed number of admissible Frobenius graph blocks
over any retained set of auxiliary labels of the indicated size. -/

noncomputable section
namespace ReviewMatroid

open CaioloFerroniHoster Finset MixedSelection MixedStages MixedAmbient
open scoped Classical Matroid

variable {k K : Type} [Field k] [Field K] [Fintype k] [Fintype K] [Algebra k K]

/-- Every feasible pair of cardinalities gives a finite simple rank-five matroid
with both polynomials computed from its flags by the Davis rank-five formulas. -/
theorem realize (hF : Fintype.card k = 17) (hK : Module.finrank k K = 4)
    (m b : ℕ) (m_low : 5 ≤ m) (m_high : m ≤ 17^4) (capacity : b ≤ m * 17^12) :
    ∃ M : Matroid (Point k (K × K) K), DeletionChain.RankFiveSimple M ∧
      matroidDualChow M = MixedRootCriterion.H (MixedFlagBridge.actualTriple m b 3) ∧
      matroidDualAugmented M = MixedRootCriterion.F (MixedFlagBridge.actualTriple m b 4) := by
  classical
  have cardK : Fintype.card K = 17^4 := by
    rw [Module.card_eq_pow_finrank (K := k), hK, hF]
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset K))
    (n := m) (by simpa [card_univ, cardK] using m_high)
  obtain ⟨S, hS, sizeS⟩ := exists_subset_card_eq (s := fibres A)
    (n := b) (by rw [card_fibres, hA, cardK]; exact capacity)
  have support : ∀ a ∈ S, a 3 ∈ A := fun _ ha => mem_fibres.mp (hS ha)
  refine ⟨ambientStage hK A S, ?_, ?_⟩
  · obtain ⟨simplicity, rank⟩ := stage_rank_simple hK A S support (hA.symm ▸ m_low)
    rw [MixedStageTransport.ambient_copy hK A S support]
    exact ⟨(Matroid.eRank_map _ (Function.Embedding.injective _).injOn).trans rank,
      GroundGeometry.embedded_simple _ _ simplicity⟩
  · obtain ⟨d, l⟩ := stage_shape hK A S support
    have dimension : Module.finrank k (K × K) = 8 := by rw [Module.finrank_prod, hK]
    obtain ⟨ph, pf⟩ := MixedFlagBridge.actualPolynomials (stageBlocks hK A S support) hF dimension d l
    obtain ⟨th, tf⟩ := MixedStageTransport.ambient_pair hK A S support
    have cm : Fintype.card A = m := by simpa using hA
    have cb : Fintype.card S = b := by simpa using sizeS
    rw [cm, cb] at ph pf
    exact ⟨th.trans ph, tf.trans pf⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- One fewer block than in the proposed external comparison witness. -/
theorem exists_neighbor :
    ∃ (k K : Type) (_ : Field k) (_ : Field K) (_ : Fintype k) (_ : Fintype K)
      (_ : Algebra k K) (M : Matroid (Point k (K × K) K)), DeletionChain.RankFiveSimple M ∧
      matroidDualChow M = MixedRootCriterion.H (MixedCertificate.triple 72616 42184423653117790794 3) ∧
      matroidDualAugmented M = MixedRootCriterion.F (MixedCertificate.triple 72616 42184423653117790794 4) := by
  obtain ⟨k,K,fieldk,fieldK,ftk,ftK,alg,hF,hK,_⟩ := finite_field_realisation
  let := fieldk
  let := fieldK
  let := ftk
  let := ftK
  let := alg
  obtain ⟨M, simple, ph, pf⟩ := realize hF hK 72616 42184423653117790794 (by decide)
    (by decide) (by decide)
  refine ⟨k, K, fieldk, fieldK, ftk, ftK, alg, M, simple, ph.trans ?_, pf.trans ?_⟩
  · apply congrArg MixedRootCriterion.H
    decide +kernel
  · apply congrArg MixedRootCriterion.F
    decide +kernel

#print axioms realize
#print axioms exists_neighbor
end ReviewMatroid
end
