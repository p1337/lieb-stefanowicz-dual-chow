import LabelTransport

/-! All stage matroids live on one ambient type. Deleting a retained auxiliary point
erases its label and filters exactly the vectors whose last coefficient is that label. -/

namespace MixedAmbient

open CaioloFerroniHoster CFHDeletion Finset
open scoped Classical Matroid
noncomputable section

variable {k K : Type} [Field k] [Field K] [Fintype k] [Fintype K] [Algebra k K]

/-- All projective points, together with just the retained auxiliary labels. -/
def ground (A : Finset K) : Set (Point k (K × K) K) :=
  {z | match z with | Sum.inl _ => True | Sum.inr x => x ∈ A}

omit [Fintype k] [Fintype K] in
theorem ground_eq_range (A : Finset K) :
    ground (k := k) A = Set.range (CFHTransport.liftPoint (F := k) (V := K × K)
      (Function.Embedding.subtype (fun x : K => x ∈ A))) := by
  ext z
  cases z with
  | inl L =>
    constructor
    · exact fun _ => ⟨Sum.inl L, rfl⟩
    · exact fun _ => True.intro
  | inr x =>
    constructor
    · intro hx
      exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
    · rintro ⟨L | y, h⟩
      · contradiction
      · exact Sum.inr.inj h ▸ y.property

/-- The single ambient K matroid at parameter sets A and S. -/
def ambientStage (hK : Module.finrank k K = 4) (A : Finset K) (S : Finset (Fin 4 → K)) :
    Matroid (Point k (K × K) K) :=
  (coalescedMatroid (selectBlocks (frobeniusBlocks hK) (fun a => a ∈ S))) ↾ ground A

theorem ambient_ground (hK : Module.finrank k K = 4) (A : Finset K) (S : Finset (Fin 4 → K)) :
    (ambientStage hK A S).E = ground (k := k) A := rfl

theorem marker_mem_ground (hK : Module.finrank k K = 4) (A : Finset K) (S : Finset (Fin 4 → K))
    (x : K) : Sum.inr x ∈ (ambientStage hK A S).E ↔ x ∈ A := Iff.rfl

omit [Fintype k] [Fintype K] in
theorem ground_erase (A : Finset K) (x : K) :
    ground (k := k) A \ {Sum.inr x} = ground (k := k) (A.erase x) := by
  ext z
  cases z with
  | inl L => simp [ground]
  | inr y => simp [ground, and_comm]

/-- Reindex the same graph blocks using a single filtered subtype instead of nested subtypes. -/
theorem filtered_blocks (hK : Module.finrank k K = 4) (S : Finset (Fin 4 → K)) (x : K) :
    coalescedMatroid (selectBlocks (selectBlocks (frobeniusBlocks hK) (fun a => a ∈ S))
      (fun a => a.val 3 ≠ x)) =
      coalescedMatroid (selectBlocks (frobeniusBlocks hK) (fun a => a ∈ S.filter (fun a => a 3 ≠ x))) := by
  classical
  apply Matroid.ext_indep (by simp)
  intro I _
  let J := I.toFinite.toFinset
  have hJ : (J : Set (Point k (K × K) K)) = I := Set.Finite.coe_toFinset _
  rw [← hJ, coalescedMatroid_indep, coalescedMatroid_indep]
  constructor
  · rintro ⟨free, size, blocks⟩
    refine ⟨free, size, ?_⟩
    intro a ha
    have h := mem_filter.mp a.property
    exact blocks ⟨⟨a.val,h.1⟩,h.2⟩ ha
  · rintro ⟨free, size, blocks⟩
    refine ⟨free, size, ?_⟩
    intro a ha
    exact blocks ⟨a.val.val, mem_filter.mpr ⟨a.val.property,a.property⟩⟩ ha

/-- Equality of Mathlib matroids under one element deletion. -/
theorem stage_delete (hK : Module.finrank k K = 4) (A : Finset K) (S : Finset (Fin 4 → K)) (x : K) :
    (ambientStage hK A S) ＼ {Sum.inr x} =
      ambientStage hK (A.erase x) (S.filter (fun a => a 3 ≠ x)) := by
  unfold ambientStage
  rw [delete_selected_graphs, filtered_blocks, ground_erase]

#print axioms stage_delete
end
end MixedAmbient
