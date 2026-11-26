import AmbientStages
import MixedStages

/-! The ambient deletion stages and the matroids counted on their actual label
types have the same ranked flat flags and the same two real polynomials. -/

namespace MixedStageTransport

open CaioloFerroniHoster CFHDeletion CFHTransport MixedAmbient MixedStages
open scoped Classical Matroid
noncomputable section

variable {k K : Type} [Field k] [Field K] [Fintype k] [Fintype K] [Algebra k K]

/-- The point embedding from the selected-label type to the ambient field. -/
def stageEmbedding (A : Finset K) : Point k (K × K) A ↪ Point k (K × K) K :=
  liftPoint (Function.Embedding.subtype (fun x : K => x ∈ A))

theorem ambient_copy (hK : Module.finrank k K = 4) (A : Finset K)
    (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A) :
    ambientStage hK A S =
      (coalescedMatroid (stageBlocks hK A S supp)).mapEmbedding (stageEmbedding A) := by
  unfold ambientStage stageEmbedding
  rw [ground_eq_range]
  apply restricted_copy
  intro b
  apply Prod.ext
  · rfl
  · change {b.val 3} = Finset.map (Function.Embedding.subtype (fun x : K => x ∈ A)) {⟨b.val 3, supp b.val b.property⟩}
    rw [Finset.map_singleton]
    rfl

/-- Component order is dual Chow, then dual right augmented Chow. -/
theorem ambient_pair (hK : Module.finrank k K = 4) (A : Finset K)
    (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A) :
    matroidDualChow (ambientStage hK A S) = matroidDualChow (coalescedMatroid (stageBlocks hK A S supp)) ∧
    matroidDualAugmented (ambientStage hK A S) = matroidDualAugmented (coalescedMatroid (stageBlocks hK A S supp)) := by
  rw [ambient_copy hK A S supp]
  exact polynomials_map _ _

#print axioms MixedStageTransport.ambient_copy
#print axioms MixedStageTransport.ambient_pair

end
end MixedStageTransport
