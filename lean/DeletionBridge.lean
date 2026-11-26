import Conjectures.CaioloFerroniHosterMatroid
import Conjectures.CaioloFerroniHosterGraphs
import Mathlib.Combinatorics.Matroid.Minor.Delete

/-!
Deleting an auxiliary point from a partially coalesced Davis matroid.

The public construction in CaioloFerroniHosterMatroid accepts any valid
family of blocks. We prove an equality of Mathlib matroids: after deleting a
marked point, removing every block with that label gives the same deletion.
A block has just one auxiliary point. Any independent set in that block that
avoids the auxiliary point fits inside a geometric four-space.
-/

namespace CFHDeletion

open CaioloFerroniHoster
open scoped Classical Matroid

noncomputable section

variable {F V X B : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Module.Finite F V]
variable (blocks : Blocks (F := F) (V := V) (X := X) B)

/-- Any subfamily of an admissible collection remains an admissible collection. -/
def selectBlocks (select : B → Prop) :
    Blocks (F := F) (V := V) (X := X) {b // select b} where
  frame b := blocks.frame b.val
  rank_five b := blocks.rank_five b.val
  inf_rank_le h := blocks.inf_rank_le (fun e => h (Subtype.ext e))

variable (label : B → X)
variable (shape : ∀ b, (blocks.frame b).2 = {label b})
include shape

/-- A free-independent subset avoiding the marked point of its block has at
most four points. The proof uses the span inside the actual projective space. -/
theorem card_le_four_of_avoids {b : B} {I : Finset (Point F V X)}
    (ind : freeIndependent I) (avoids : Sum.inr (label b) ∉ I)
    (inside : spanPoints I ≤ blocks.frame b) : I.card ≤ 4 := by
  classical
  let W := (blocks.frame b).1
  have span_small : spanPoints I ≤ (W, (∅ : Finset X)) := by
    rw [spanPoints_le]
    intro p hp
    have hp' : pointFrame p ≤ blocks.frame b := spanPoints_le.mp inside hp
    cases p with
    | inl l => exact ⟨hp'.1, le_rfl⟩
    | inr y =>
      have hmem : y ∈ (blocks.frame b).2 := hp'.2 (Finset.mem_singleton_self y)
      rw [shape b, Finset.mem_singleton] at hmem
      subst y
      exact False.elim (avoids hp)
  have four := blocks.rank_five b
  simp [frameRank, shape] at four
  have bound := frameRank_mono span_small
  rw [ind] at bound
  simp [frameRank, W] at bound
  omega

/-- Equality of the actual independent predicates on finite sets of surviving
points for the full selected family and the family with one label removed. -/
theorem surviving_indep_iff (x : X) {I : Finset (Point F V X)}
    (avoids : Sum.inr x ∉ I) :
    coalescedIndependent blocks I ↔
      coalescedIndependent (selectBlocks blocks (fun b => label b ≠ x)) I := by
  constructor
  · rintro ⟨hi, hc, hb⟩
    exact ⟨hi, hc, fun b h => hb b.val h⟩
  · rintro ⟨hi, hc, hb⟩
    refine ⟨hi, hc, fun b h => ?_⟩
    by_cases hx : label b = x
    · exact card_le_four_of_avoids blocks label shape hi (hx.symm ▸ avoids) h
    · exact hb ⟨b, hx⟩ h

/-- Equality of Mathlib deletions, with both matroids on the common ambient
type. On the right the unused label is removed from the ground by the same
deletion. No choice of the surviving subfamily by cardinality is required. -/
theorem delete_marked_point [Finite (Point F V X)] (x : X) :
    (coalescedMatroid blocks) ＼ {Sum.inr x} =
      (coalescedMatroid (selectBlocks blocks (fun b => label b ≠ x))) ＼ {Sum.inr x} := by
  classical
  apply Matroid.ext_indep (by simp [Matroid.delete_ground])
  intro I hI
  have avoids : Sum.inr x ∉ I := by
    intro hx
    exact (hI hx).2 (Set.mem_singleton _)
  let J := I.toFinite.toFinset
  have hj : (J : Set (Point F V X)) = I := Set.Finite.coe_toFinset _
  have hjx : Sum.inr x ∉ J := by simpa [J] using avoids
  rw [Matroid.delete_indep_iff, Matroid.delete_indep_iff]
  apply and_congr_left
  intro _
  rw [← hj, coalescedMatroid_indep, coalescedMatroid_indep]
  exact surviving_indep_iff blocks label shape x hjx

/-- On any chosen ground set, deletion removes the distinguished point and the
blocks carrying its label. This formulation permits fewer than all labels. -/
theorem delete_on_ground [Finite (Point F V X)] (x : X) (R : Set (Point F V X)) :
    ((coalescedMatroid blocks) ↾ R) ＼ {Sum.inr x} =
      (coalescedMatroid (selectBlocks blocks (fun b => label b ≠ x))) ↾ (R \ {Sum.inr x}) := by
  have subset : R \ {Sum.inr x} ⊆ Set.univ \ {Sum.inr x} :=
    fun p hp => ⟨Set.mem_univ p, hp.2⟩
  have eqn := congrArg (fun M : Matroid (Point F V X) => M ↾ (R \ {Sum.inr x}))
    (delete_marked_point blocks label shape x)
  simp only [Matroid.delete_eq_restrict, coalescedMatroid_ground,
    Matroid.restrict_restrict_eq _ subset] at eqn
  simpa only [Matroid.delete_eq_restrict, Matroid.restrict_ground_eq,
    Matroid.restrict_restrict_eq _ Set.sdiff_subset] using eqn

omit shape

section Graphs

variable {k K : Type} [Field k] [Field K] [Fintype k] [Fintype K] [Algebra k K]

/-- The admissible Frobenius graph family. The geometric estimates come from
the published CaioloFerroniHosterGraphs module. -/
def frobeniusBlocks (degree : Module.finrank k K = 4) :
    Blocks (F := k) (V := K × K) (X := K) (Fin 4 → K) where
  frame a := (graphSpace a, {a 3})
  rank_five a := by
    change Module.finrank k (graphSpace a : Submodule k (K × K)) +
      ({a 3} : Finset K).card = 5
    simp [graphSpace_finrank degree]
  inf_rank_le {a b} neq := by
    change Module.finrank k (graphSpace a ⊓ graphSpace b : Submodule k (K × K)) +
      (({a 3} : Finset K) ∩ {b 3}).card ≤ 3
    by_cases same : a 3 = b 3
    · have bound := graphSpace_inf_same_label (F := k) neq same
      simp [same]
      omega
    · have bound := graphSpace_inf_finrank (F := k) neq 3 (fun i hi => by omega)
      simpa [same] using bound

/-- The geometric deletion bridge for any actually selected subset of the
Frobenius graphs and any actually retained ground set. Taking R to be all the
geometric points and the selected auxiliary labels gives the note's model. -/
theorem delete_selected_graphs (degree : Module.finrank k K = 4)
    (select : (Fin 4 → K) → Prop) (x : K) (R : Set (Point k (K × K) K)) :
    ((coalescedMatroid (selectBlocks (frobeniusBlocks degree) select)) ↾ R) ＼ {Sum.inr x} =
      (coalescedMatroid (selectBlocks (selectBlocks (frobeniusBlocks degree) select)
        (fun a => a.val 3 ≠ x))) ↾ (R \ {Sum.inr x}) := by
  exact delete_on_ground (selectBlocks (frobeniusBlocks degree) select) (fun a => a.val 3) (fun _ => rfl) x R

end Graphs

#print axioms CFHDeletion.delete_selected_graphs

end

end CFHDeletion
