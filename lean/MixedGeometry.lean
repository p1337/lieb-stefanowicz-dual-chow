import Conjectures.CaioloFerroniHoster

/-! Simplicity and rank of partial coalescences. The independent-set arguments
are adapted from Cinna Davis's MIT-licensed witness_simple and witness_rank,
with arbitrary block families and auxiliary labels. -/

noncomputable section
namespace MixedGeometry
open CaioloFerroniHoster Finset Submodule
open scoped Classical

variable {F V X B : Type} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V]
variable (g : Blocks (F := F) (V := V) (X := X) B)

theorem simple : IsSimple (coalescedMatroid g) := by
  intro I hI
  apply indep_of_free_of_card_le_four g _ (hI.trans (by decide))
  induction I using Finset.induction_on with
  | empty => simp [freeIndependent, CaioloFerroniHoster.spanPoints]
  | @insert e I he ih =>
    rw [Finset.card_insert_of_notMem he] at hI
    have hfree := ih (by omega)
    refine (freeIndependent_insert hfree).2 (Or.inr ?_)
    intro hc
    have hr : frameRank (CaioloFerroniHoster.spanPoints I) ≤ 1 := (span_rank_le_card I).trans (by omega)
    have hle : pointFrame e ≤ CaioloFerroniHoster.spanPoints I := hc
    have hEq : pointFrame e = CaioloFerroniHoster.spanPoints I := by
      by_contra hn
      have h := frameRank_strictMono (lt_of_le_of_ne hle hn)
      rw [pointFrame_rank] at h
      omega
    obtain hzero | hone : I.card = 0 ∨ I.card = 1 := by omega
    · have hh := congrArg frameRank hEq
      rw [pointFrame_rank, hfree, hzero] at hh
      contradiction
    · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hone
      subst I
      rw [show CaioloFerroniHoster.spanPoints {f} = pointFrame f by simp [CaioloFerroniHoster.spanPoints]] at hEq
      have hpoint : Function.Injective (pointFrame (F := F) (V := V) (X := X)) := by
        intro x y hh
        cases x <;> cases y
        · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst hh))
        · have hz := congrArg Prod.snd hh
          simp [pointFrame] at hz
        · have hz := congrArg Prod.snd hh
          simp [pointFrame] at hz
        · exact congrArg Sum.inr (Finset.singleton_injective (congrArg Prod.snd hh))
      exact he (hpoint hEq ▸ mem_singleton_self f)

theorem rank_five [Fintype X] (mark : ∀ b, (g.frame b).2.card = 1) (hk : 5 ≤ Fintype.card X) :
    (coalescedMatroid g).eRank = 5 := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset X)) (by simpa using hk)
  let J : Finset (Point F V X) := A.map ⟨Sum.inr, Sum.inr_injective⟩
  have hj : J.card = 5 := by simpa [J] using hA.2
  have hs : CaioloFerroniHoster.spanPoints J = (⊥, A) := by
    apply le_antisymm
    · rw [spanPoints_le]
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
      exact ⟨le_rfl, singleton_subset_iff.mpr hx⟩
    · refine ⟨bot_le, ?_⟩
      intro x hx
      have he : (Sum.inr x : Point F V X) ∈ J := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact (spanPoints_le.mp (le_refl (CaioloFerroniHoster.spanPoints J)) he).2 (mem_singleton_self x)
  have hbase : (coalescedMatroid g).Indep (J : Set _) := by
    refine (coalescedMatroid_indep g).2 ⟨?_, hj.le, ?_⟩
    · rw [freeIndependent, hs, hj]
      change Module.finrank F (⊥ : Submodule F V) + A.card = 5
      rw [finrank_bot, zero_add, hA.2]
    · intro b hb
      rw [hs] at hb
      have h := Finset.card_le_card hb.2
      rw [hA.2, mark b] at h
      omega
  have hcl := hbase.isBasis_closure
  have hu : (coalescedMatroid g).closure J = (coalescedMatroid g).E := by
    refine le_antisymm ((coalescedMatroid g).closure_subset_ground _) ?_
    intro e he
    by_contra hnot
    have heJ : e ∉ J := fun h => hnot ((coalescedMatroid g).subset_closure _ hbase.subset_ground h)
    have hi := (hbase.notMem_closure_iff_of_notMem heJ he).mp hnot
    have hcard := ((coalescedMatroid_indep g).mp
      (Finset.coe_insert e J ▸ hi)).2.1
    rw [Finset.card_insert_of_notMem heJ, hj] at hcard
    omega
  rw [hu] at hcl
  rw [Matroid.eRank_def, ← hcl.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard, hj]
  rfl


#print axioms MixedGeometry.simple
#print axioms MixedGeometry.rank_five
end MixedGeometry
end
