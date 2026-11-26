import MixedGeometry
import DeletionBridge

/-! Selected Frobenius graphs on the retained label type, so its size equals
the Boolean parameter in the flag calculation. -/
noncomputable section
open CaioloFerroniHoster Finset Submodule
open scoped Classical
namespace MixedStages
variable {k K : Type} [Field k] [Field K] [Fintype k] [Fintype K] [Algebra k K]

def stageBlocks (hK : Module.finrank k K = 4) (A : Finset K)
    (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A) :
    Blocks (F := k) (V := K × K) (X := A) S where
  frame a := (graphSpace a.val, {⟨a.val 3, supp a.val a.property⟩})
  rank_five a := by
    change Module.finrank k (graphSpace a.val : Submodule k (K × K)) +
      ({⟨a.val 3, supp a.val a.property⟩} : Finset A).card = 5
    simp [graphSpace_finrank hK]
  inf_rank_le {a b} neq := by
    have distinct : a.val ≠ b.val := fun h => neq (Subtype.ext h)
    simp only [frameRank, Prod.mk_inf_mk, Finset.inf_eq_inter]
    by_cases he : a.val 3 = b.val 3
    · have hr := graphSpace_inf_same_label (F := k) distinct he
      have eqLabel : (⟨a.val 3, supp a.val a.property⟩ : A) =
          ⟨b.val 3, supp b.val b.property⟩ := Subtype.ext he
      simpa [eqLabel] using (show Module.finrank k (graphSpace a.val ⊓ graphSpace b.val : Submodule k (K × K)) + 1 ≤ 3 by omega)
    · have hr := graphSpace_inf_finrank (F := k) distinct 3 (fun i hi => by omega)
      have hn : (⟨a.val 3, supp a.val a.property⟩ : A) ≠
          ⟨b.val 3, supp b.val b.property⟩ := fun h => he (congrArg Subtype.val h)
      simpa [hn] using hr

theorem stage_shape (hK : Module.finrank k K = 4) (A : Finset K)
    (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A) :
    (∀ s, Module.finrank k ((stageBlocks hK A S supp).frame s).1 = 4) ∧
    (∀ s, ((stageBlocks hK A S supp).frame s).2.card = 1) := by
  exact ⟨fun _ => graphSpace_finrank hK _, fun _ => card_singleton _⟩

theorem stage_rank_simple (hK : Module.finrank k K = 4) (A : Finset K)
    (S : Finset (Fin 4 → K)) (supp : ∀ a ∈ S, a 3 ∈ A) (hm : 5 ≤ A.card) :
    let M := coalescedMatroid (stageBlocks hK A S supp)
    IsSimple M ∧ M.eRank = 5 := by
  exact ⟨MixedGeometry.simple _, MixedGeometry.rank_five _ (stage_shape hK A S supp).2
    (by simpa using hm)⟩

#print axioms stage_rank_simple
end MixedStages
end
