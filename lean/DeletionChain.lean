import MixedFlagBridge
import MixedRootCounts
import RootLocations
import RootMultiplicity
import StageTransport
import GroundGeometry
import SelectionWitness

/-! A single existential theorem for a finite, simple, rank-five matroid and
three successive one-element deletions realizing all four splitting profiles
for the dual Chow and dual right augmented Chow polynomials. -/

noncomputable section
namespace DeletionChain
open CaioloFerroniHoster MixedSelection MixedStages MixedAmbient GroundGeometry
open scoped Classical Matroid

variable {k K : Type} [Field k] [Field K] [Fintype k] [Fintype K] [Algebra k K]

/-- Every row is a genuine rank-five matroid, simple on its actual ground. -/
def RankFiveSimple {E : Type} (M : Matroid E) : Prop := M.eRank = 5 ∧ SimpleOnGround M

private theorem row_rank_simple (hK : Module.finrank k K = 4) (A : Finset K)
    (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A) (hm : 5 ≤ A.card) :
    RankFiveSimple (ambientStage hK A S) := by
  obtain ⟨simplicity, rank⟩ := stage_rank_simple hK A S supp hm
  rw [MixedStageTransport.ambient_copy hK A S supp]
  exact ⟨(Matroid.eRank_map _ (Function.Embedding.injective _).injOn).trans rank,
    embedded_simple _ _ simplicity⟩

private theorem row_polynomials (hF : Fintype.card k = 17) (hK : Module.finrank k K = 4)
    (A : Finset K) (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A)
    (m b : ℕ) (sizes : A.card = m ∧ S.card = b)
    (row : (m,b) ∈ [(MixedCertificate.markersFirst, MixedCertificate.blocksBefore),
       (MixedCertificate.markersBefore, MixedCertificate.blocksBefore),
       (MixedCertificate.markersAfter, MixedCertificate.blocksAfter),
       (MixedCertificate.markersLast, MixedCertificate.blocksAfter)]) :
    matroidDualChow (ambientStage hK A S) = MixedRootCriterion.H (MixedCertificate.triple m b 3) ∧
    matroidDualAugmented (ambientStage hK A S) = MixedRootCriterion.F (MixedCertificate.triple m b 4) := by
  let g := stageBlocks hK A S supp
  have dimension : Module.finrank k (K × K) = 8 := by rw [Module.finrank_prod, hK]
  obtain ⟨d, l⟩ := stage_shape hK A S supp
  obtain ⟨ph, pf⟩ := MixedFlagBridge.actualPolynomials g hF dimension d l
  obtain ⟨rh, rf⟩ := MixedFlagBridge.fourNumericalRows row
  obtain ⟨th, tf⟩ := MixedStageTransport.ambient_pair hK A S supp
  have cm : Fintype.card A = m := by simpa using sizes.1
  have cb : Fintype.card S = b := by simpa using sizes.2
  rw [cm, cb, rh] at ph
  rw [cm, cb, rf] at pf
  exact ⟨th.trans ph, tf.trans pf⟩

/-- All three deleted elements belong to the ground at the time of deletion.
All four simplicity and rank claims refer to the same four matroids used for
the two actual characteristic-kernel polynomials. -/
structure Witness (k K : Type) [Field k] [Field K] [Algebra k K] where
  M0 : Matroid (Point k (K × K) K)
  M1 : Matroid (Point k (K × K) K)
  M2 : Matroid (Point k (K × K) K)
  M3 : Matroid (Point k (K × K) K)
  e : Point k (K × K) K
  p : Point k (K × K) K
  f : Point k (K × K) K
  e_mem : e ∈ M0.E
  p_mem : p ∈ M1.E
  f_mem : f ∈ M2.E
  step1 : M0 ＼ {e} = M1
  step2 : M1 ＼ {p} = M2
  step3 : M2 ＼ {f} = M3
  geo0 : RankFiveSimple M0
  geo1 : RankFiveSimple M1
  geo2 : RankFiveSimple M2
  geo3 : RankFiveSimple M3
  H0 : (matroidDualChow M0).Splits
  F0 : (matroidDualAugmented M0).Splits
  H1 : ¬ (matroidDualChow M1).Splits
  F1 : (matroidDualAugmented M1).Splits
  H2 : (matroidDualChow M2).Splits
  F2 : ¬ (matroidDualAugmented M2).Splits
  H3 : ¬ (matroidDualChow M3).Splits
  F3 : ¬ (matroidDualAugmented M3).Splits
  counts0 : (matroidDualChow M0).roots.card = 4 ∧ (matroidDualAugmented M0).roots.card = 5
  counts1 : (matroidDualChow M1).roots.card = 0 ∧ (matroidDualAugmented M1).roots.card = 5
  counts2 : (matroidDualChow M2).roots.card = 4 ∧ (matroidDualAugmented M2).roots.card = 1
  counts3 : (matroidDualChow M3).roots.card = 0 ∧ (matroidDualAugmented M3).roots.card = 1
  located0 : RootLocations.Located (matroidDualChow M0) (matroidDualAugmented M0)
  located1 : RootLocations.Located (matroidDualChow M1) (matroidDualAugmented M1)
  located2 : RootLocations.Located (matroidDualChow M2) (matroidDualAugmented M2)
  located3 : RootLocations.Located (matroidDualChow M3) (matroidDualAugmented M3)
  simple_roots0 : (matroidDualChow M0).Separable ∧ (matroidDualAugmented M0).Separable
  simple_roots1 : (matroidDualChow M1).Separable ∧ (matroidDualAugmented M1).Separable
  simple_roots2 : (matroidDualChow M2).Separable ∧ (matroidDualAugmented M2).Separable
  simple_roots3 : (matroidDualChow M3).Separable ∧ (matroidDualAugmented M3).Separable

theorem exists_chain :
    ∃ (k K : Type) (_ : Field k) (_ : Field K) (_ : Fintype k) (_ : Fintype K)
      (_ : Algebra k K), Fintype.card k = 17 ∧ Module.finrank k K = 4 ∧
        Nonempty (Witness k K) := by
  obtain ⟨k,K,fieldk,fieldK,ftk,ftK,alg,hF,hK,⟨r⟩⟩ := MixedSelection.finite_field_realisation
  let := fieldk
  let := fieldK
  let := ftk
  let := ftK
  let := alg
  refine ⟨k, K, fieldk, fieldK, ftk, ftK, alg, hF, hK, ?_⟩
  have one := stage_delete hK r.A0 r.B0 r.e
  have two := stage_delete hK r.A1 r.B1 r.p
  have three := stage_delete hK r.A2 r.B2 r.f
  rw [r.A01, r.B01] at one
  rw [r.A12, r.B12] at two
  rw [r.A23, r.B23] at three
  obtain ⟨h0,f0⟩ := row_polynomials hF hK r.A0 r.B0 r.support0 _ _ r.row0 (by decide)
  obtain ⟨h1,f1⟩ := row_polynomials hF hK r.A1 r.B1 r.support1 _ _ r.row1 (by decide)
  obtain ⟨h2,f2⟩ := row_polynomials hF hK r.A2 r.B2 r.support2 _ _ r.row2 (by decide)
  obtain ⟨h3,f3⟩ := row_polynomials hF hK r.A3 r.B3 r.support3 _ _ r.row3 (by decide)
  obtain ⟨sh0,sf0,sh1,sf1,sh2,sf2,sh3,sf3⟩ := MixedRootCriterion.deletionChain
  obtain ⟨ch0,cf0,ch1,cf1,ch2,cf2,ch3,cf3⟩ := MixedRootCounts.rowCounts
  obtain ⟨ph0,pf0,ph1,pf1,ph2,pf2,ph3,pf3⟩ := MixedCertificate.allCoefficientsPositive
  obtain ⟨mh0,mf0,mh1,mf1,mh2,mf2,mh3,mf3⟩ := MixedMultiplicity.chain_separable
  refine ⟨⟨_,_,_,_,Sum.inr r.e, Sum.inr r.p, Sum.inr r.f,
    (marker_mem_ground hK _ _ _).mpr r.e_mem, (marker_mem_ground hK _ _ _).mpr r.p_mem,
    (marker_mem_ground hK _ _ _).mpr r.f_mem, one, two, three,
    row_rank_simple hK _ _ r.support0 (by rw [r.row0.1]; decide),
    row_rank_simple hK _ _ r.support1 (by rw [r.row1.1]; decide),
    row_rank_simple hK _ _ r.support2 (by rw [r.row2.1]; decide),
    row_rank_simple hK _ _ r.support3 (by rw [r.row3.1]; decide),
    (by rw [h0]; exact sh0), (by rw [f0]; exact sf0), (by rw [h1]; exact sh1), (by rw [f1]; exact sf1), (by rw [h2]; exact sh2), (by rw [f2]; exact sf2), (by rw [h3]; exact sh3), (by rw [f3]; exact sf3),
    (by rw [h0,f0]; exact ⟨ch0,cf0⟩),
    (by rw [h1,f1]; exact ⟨ch1,cf1⟩),
    (by rw [h2,f2]; exact ⟨ch2,cf2⟩),
    (by rw [h3,f3]; exact ⟨ch3,cf3⟩),
    (by rw [h0,f0]; exact RootLocations.located _ _ ph0 pf0),
    (by rw [h1,f1]; exact RootLocations.located _ _ ph1 pf1),
    (by rw [h2,f2]; exact RootLocations.located _ _ ph2 pf2),
    (by rw [h3,f3]; exact RootLocations.located _ _ ph3 pf3),
    (by rw [h0,f0]; exact ⟨mh0,mf0⟩),
    (by rw [h1,f1]; exact ⟨mh1,mf1⟩),
    (by rw [h2,f2]; exact ⟨mh2,mf2⟩),
    (by rw [h3,f3]; exact ⟨mh3,mf3⟩)⟩⟩

#print axioms exists_chain
end DeletionChain
end
