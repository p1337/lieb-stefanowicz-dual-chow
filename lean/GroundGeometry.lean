import MixedGeometry
import Mathlib.Combinatorics.Matroid.Map

/-! Simplicity on the ground set is invariant under embedding the carrier. -/
noncomputable section
namespace GroundGeometry

def SimpleOnGround {E : Type} (M : Matroid E) : Prop :=
  ∀ I : Finset E, (I : Set E) ⊆ M.E → I.card ≤ 2 → M.Indep (I : Set E)

theorem embedded_simple {E Y : Type} [Finite E] (M : Matroid E)
    (e : E ↪ Y) (simple : CaioloFerroniHoster.IsSimple M) :
    SimpleOnGround (M.mapEmbedding e) := by
  classical
  intro I hground hcard
  have rng : (I : Set Y) ⊆ Set.range e := hground.trans (Set.image_subset_range _ _)
  let J := (e ⁻¹' (I : Set Y)).toFinite.toFinset
  have coeJ : (J : Set E) = e ⁻¹' (I : Set Y) := Set.Finite.coe_toFinset _
  have image : J.map e = I := by
    apply Finset.coe_injective
    rw [Finset.coe_map, coeJ, Set.image_preimage_eq_of_subset rng]
  have hJ : J.card ≤ 2 := by simpa only [← image, Finset.card_map] using hcard
  have hi := simple J hJ
  rw [coeJ] at hi
  exact (Matroid.mapEmbedding_indep_iff).2 ⟨hi, rng⟩

#print axioms embedded_simple
end GroundGeometry
end
