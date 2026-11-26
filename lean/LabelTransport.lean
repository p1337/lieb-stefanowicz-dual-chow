import Conjectures.CaioloFerroniHoster
import DeletionBridge

/-! Relabelling a coalesced matroid along an injection on its auxiliary points
identifies it with the restriction to their image. The last results transport
the ranked flags and both rank-five dual polynomials. -/

namespace CFHTransport

open CaioloFerroniHoster
open scoped Classical Matroid

noncomputable section

variable {F V X Y B : Type} [Field F] [AddCommGroup V] [Module F V]
variable (f : X ↪ Y)

/-- Keep the projective points and embed only the auxiliary points. -/
def liftPoint : Point F V X ↪ Point F V Y :=
  (Function.Embedding.refl _).sumMap f

/-- Relabel the free part of a product-lattice frame. -/
def liftFrame (A : Frame F V X) : Frame F V Y := (A.1, A.2.map f)

@[simp] theorem liftRank (A : Frame F V X) : frameRank (liftFrame f A) = frameRank A := by
  change Module.finrank F A.1 + (A.2.map f).card = Module.finrank F A.1 + A.2.card
  rw [Finset.card_map]

@[simp] theorem liftLE {A A' : Frame F V X} : liftFrame f A ≤ liftFrame f A' ↔ A ≤ A' := by
  change A.1 ≤ A'.1 ∧ A.2.map f ⊆ A'.2.map f ↔ A.1 ≤ A'.1 ∧ A.2 ⊆ A'.2
  rw [Finset.map_subset_map]

theorem liftSup (A A' : Frame F V X) : liftFrame f (A ⊔ A') = liftFrame f A ⊔ liftFrame f A' := by
  classical
  apply Prod.ext
  · rfl
  · exact Finset.map_union _ _

theorem liftAtom (x : Point F V X) :
    liftFrame f (pointFrame x) = pointFrame (liftPoint f x) := by
  cases x with
  | inl L => exact Prod.ext rfl (Finset.map_empty _)
  | inr x => exact Prod.ext rfl (Finset.map_singleton _ _)

theorem liftSpan (I : Finset (Point F V X)) :
    spanPoints (I.map (liftPoint f)) = liftFrame f (spanPoints I) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [CaioloFerroniHoster.spanPoints, liftFrame]; rfl
  | insert x I hx ih =>
    rw [Finset.map_insert, spanPoints_insert, spanPoints_insert, ih, liftSup, liftAtom]

section Geometry

variable [Module.Finite F V]
variable (small : Blocks (F := F) (V := V) (X := X) B)
variable (large : Blocks (F := F) (V := V) (X := Y) B)
variable (matchFrames : ∀ b, large.frame b = liftFrame f (small.frame b))

include matchFrames

omit [Module.Finite F V] in
theorem liftIndep (I : Finset (Point F V X)) :
    coalescedIndependent large (I.map (liftPoint f)) ↔ coalescedIndependent small I := by
  simp only [coalescedIndependent, freeIndependent, liftSpan, liftRank,
    Finset.card_map, matchFrames, liftLE]

/-- A Mathlib isomorphic copy on the embedded ground. -/
theorem restricted_copy [Finite (Point F V X)] :
    (coalescedMatroid large) ↾ Set.range (liftPoint f) =
    (coalescedMatroid small).mapEmbedding (liftPoint f) := by
  classical
  let e : Point F V X ↪ Point F V Y := liftPoint f
  apply Matroid.ext_indep (by simp)
  intro I hI
  have hRange : I ⊆ Set.range e := hI
  simp only [Matroid.restrict_indep_iff, Matroid.mapEmbedding_indep_iff,
    and_congr_left_iff]
  intro _
  let J := (e ⁻¹' I).toFinite.toFinset
  have hJ : (J : Set (Point F V X)) = e ⁻¹' I := Set.Finite.coe_toFinset _
  have hImage : (J.map e : Set (Point F V Y)) = I := by
    rw [Finset.coe_map, hJ, Set.image_preimage_eq_of_subset hRange]
  change (coalescedMatroid large).Indep I ↔ (coalescedMatroid small).Indep (e ⁻¹' I)
  conv_lhs => rw [← hImage]
  conv_rhs => rw [← hJ]
  rw [coalescedMatroid_indep, coalescedMatroid_indep]
  exact liftIndep f small large matchFrames J

end Geometry

section Flags

variable (M : Matroid (Point F V X)) (e : Point F V X ↪ Point F V Y)

private theorem map_flat {S : Set (Point F V X)} (hS : M.IsFlat S) :
    (M.mapEmbedding e).IsFlat (e '' S) := by
  rw [Matroid.isFlat_iff_closure_eq, Matroid.mapEmbedding, Matroid.map_closure_eq,
    Set.preimage_image_eq _ e.injective, hS.closure]

private theorem pull_flat {T : Set (Point F V Y)} (hT : (M.mapEmbedding e).IsFlat T) :
    M.IsFlat (e ⁻¹' T) := by
  have sub : T ⊆ Set.range e :=
    hT.subset_ground.trans (Set.image_subset_range _ _)
  have cover := Set.image_preimage_eq_of_subset sub
  apply Matroid.isFlat_iff_closure_eq.mpr
  apply (Set.image_injective.mpr e.injective)
  rw [cover, ← Matroid.map_closure_eq M e e.injective.injOn]
  exact hT.closure

private theorem embedded_rank {S : Set (Point F V X)} (hS : S ⊆ M.E) :
    (M.mapEmbedding e).eRk (e '' S) = M.eRk S :=
  M.eRk_map e.injective.injOn hS

/-- A rank layer, with its upper bound, is carried bijectively to the
corresponding layer of the embedded copy by direct image. -/
def layerEquiv (A : Set (Point F V X)) (r : ℕ) :
    {C : RankedFlat M r // C.val ⊆ A} ≃
      {D : RankedFlat (M.mapEmbedding e) r // D.val ⊆ e '' A} :=
  Equiv.ofBijective
    (fun C => ⟨⟨e '' C.val.val, map_flat M e C.val.property.1,
      (embedded_rank M e C.val.property.1.subset_ground).trans C.val.property.2⟩,
      Set.image_mono C.property⟩) (by
      constructor
      · intro C D heq
        apply Subtype.ext
        apply Subtype.ext
        apply (Set.image_injective.mpr e.injective)
        exact congrArg (fun Z : {D : RankedFlat (M.mapEmbedding e) r // D.val ⊆ e '' A} =>
          Z.val.val) heq
      · intro D
        let T := e ⁻¹' D.val.val
        have incl : D.val.val ⊆ Set.range e := D.property.trans (Set.image_subset_range _ _)
        have im : e '' T = D.val.val := Set.image_preimage_eq_of_subset incl
        have hf : M.IsFlat T := pull_flat M e D.val.property.1
        have hr : M.eRk T = r := by
          rw [← embedded_rank M e hf.subset_ground, im]
          exact D.val.property.2
        have hBound : T ⊆ A := by
          rw [← Set.image_subset_image_iff e.injective, im]
          exact D.property
        exact ⟨⟨⟨T, hf, hr⟩, hBound⟩, Subtype.ext (Subtype.ext im)⟩)

/-- Bijection of flags for every rank word; ranks are preserved individually. -/
def flagEquiv : (s : List ℕ) → (A : Set (Point F V X)) →
    FlatFlag M A s ≃ FlatFlag (M.mapEmbedding e) (e '' A) s
  | [], _ => Equiv.refl _
  | r :: t, A => Equiv.sigmaCongr (layerEquiv M e A r) (fun C => flagEquiv t C.val.val)

theorem flags_map (s : List ℕ) :
    matroidFlag (M.mapEmbedding e) s = matroidFlag M s := by
  unfold matroidFlag
  rw [Matroid.mapEmbedding_ground_eq, Nat.card_congr (flagEquiv M e s M.E)]

/-- Both actual dual polynomials are invariant under this change of labels. -/
theorem polynomials_map :
    matroidDualChow (M.mapEmbedding e) = matroidDualChow M ∧
    matroidDualAugmented (M.mapEmbedding e) = matroidDualAugmented M := by
  have h := funext (flags_map M e)
  simp only [matroidDualChow, matroidDualAugmented, h, and_self]

end Flags

#print axioms CFHTransport.restricted_copy
#print axioms CFHTransport.polynomials_map

end

end CFHTransport
