import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic

/-! Joint realization of the four rows by genuine distinct coefficient tuples.
The labels are elements of a set K of size 17^4; the tuples have exactly the
type used to index the Frobenius graphs, with last coefficient as label. -/

namespace MixedSelection

open Finset
open scoped Classical
noncomputable section

/-- All coefficient vectors with last entry in A. -/
def fibres {K : Type} [Fintype K] (A : Finset K) : Finset (Fin 4 → K) :=
  (A ×ˢ (univ : Finset (Fin 3 → K))).map (Fin.snocEquiv (fun _ : Fin 4 => K)).toEmbedding

theorem card_fibres {K : Type} [Fintype K] (A : Finset K) :
    (fibres A).card = A.card * (Fintype.card K)^3 := by
  simp [fibres, card_product]

theorem mem_fibres {K : Type} [Fintype K] {a : Fin 4 → K} {A : Finset K} :
    a ∈ fibres A ↔ a 3 ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨x,u⟩, hx, rfl⟩ := Finset.mem_map.mp h
    have hlabel : (Fin.snocEquiv (fun _ : Fin 4 => K)).toEmbedding (x,u) 3 = x :=
      @Fin.snoc_last 3 (fun _ : Fin 4 => K) x u
    exact hlabel.symm ▸ (Finset.mem_product.mp hx).1
  · intro h
    refine Finset.mem_map.mpr ⟨(a 3, Fin.init a), Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, ?_⟩
    exact Fin.snoc_init_self a

/-- The four rows have linked actual label sets and linked actual tuple sets. -/
structure Realisation (K : Type) where
  A0 : Finset K
  A1 : Finset K
  A2 : Finset K
  A3 : Finset K
  B0 : Finset (Fin 4 → K)
  B1 : Finset (Fin 4 → K)
  B2 : Finset (Fin 4 → K)
  B3 : Finset (Fin 4 → K)
  e : K
  p : K
  f : K
  e_mem : e ∈ A0
  p_mem : p ∈ A1
  f_mem : f ∈ A2
  A01 : A0.erase e = A1
  A12 : A1.erase p = A2
  A23 : A2.erase f = A3
  B01 : B0.filter (fun a => a 3 ≠ e) = B1
  B12 : B1.filter (fun a => a 3 ≠ p) = B2
  B23 : B2.filter (fun a => a 3 ≠ f) = B3
  support0 : ∀ a ∈ B0, a 3 ∈ A0
  support1 : ∀ a ∈ B1, a 3 ∈ A1
  support2 : ∀ a ∈ B2, a 3 ∈ A2
  support3 : ∀ a ∈ B3, a 3 ∈ A3
  row0 : A0.card = 72617 ∧ B0.card = 42184423653169000000
  row1 : A1.card = 72616 ∧ B1.card = 42184423653169000000
  row2 : A2.card = 72615 ∧ B2.card = 42183847089113000000
  row3 : A3.card = 72614 ∧ B3.card = 42183847089113000000

theorem exists_realisation (K : Type) [Fintype K] (size : Fintype.card K = 17^4) :
    Nonempty (Realisation K) := by
  classical
  obtain ⟨A0, _, ha0⟩ := exists_subset_card_eq (s := (univ : Finset K))
    (n := 72617) (by rw [card_univ, size]; decide)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < A0.card by omega)
  let A1 := A0.erase e
  have ha1 : A1.card = 72616 := by dsimp only [A1]; rw [ card_erase_of_mem he, ha0]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A1.card by omega)
  let A2 := A1.erase p
  have ha2 : A2.card = 72615 := by dsimp only [A2]; rw [ card_erase_of_mem hp, ha1]
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < A2.card by omega)
  let A3 := A2.erase f
  have ha3 : A3.card = 72614 := by dsimp only [A3]; rw [ card_erase_of_mem hf, ha2]
  obtain ⟨C, hcsub, hc⟩ := exists_subset_card_eq (s := fibres A3)
    (n := 42183847089113000000) (by rw [card_fibres, ha3, size]; decide)
  obtain ⟨D, hdsub, hd⟩ := exists_subset_card_eq (s := fibres ({p} : Finset K))
    (n := 576564056000000) (by rw [card_fibres, card_singleton, size]; decide)
  have c3 : ∀ a ∈ C, a 3 ∈ A3 := fun a h => mem_fibres.mp (hcsub h)
  have dP : ∀ a ∈ D, a 3 = p := fun a h => mem_singleton.mp (mem_fibres.mp (hdsub h))
  have c2 : ∀ a ∈ C, a 3 ∈ A2 := fun a h => erase_subset _ _ (c3 a h)
  have c1 : ∀ a ∈ C, a 3 ∈ A1 := fun a h => erase_subset _ _ (c2 a h)
  have disj : Disjoint C D := Finset.disjoint_left.mpr fun {a} h h' =>
    (Finset.mem_erase.mp (c2 a h)).1 (dP a h')
  let B := C ∪ D
  have hb : B.card = 42184423653169000000 := by
    dsimp only [B]; rw [ card_union_of_disjoint disj, hc, hd]
  have b1 : ∀ a ∈ B, a 3 ∈ A1 := by
    intro a h
    rcases mem_union.mp h with hh | hh
    · exact c1 a hh
    · simpa [dP a hh] using hp
  refine ⟨⟨A0,A1,A2,A3,B,B,C,C,e,p,f,he,hp,hf,rfl,rfl,rfl,?_,?_,?_,?_,b1,c2,c3,
    ⟨ha0,hb⟩,⟨ha1,hb⟩,⟨ha2,hc⟩,⟨ha3,hc⟩⟩⟩
  · exact filter_eq_self.mpr fun a h => (mem_erase.mp (b1 a h)).1
  · change (C ∪ D).filter _ = C
    rw [filter_union, filter_eq_self.mpr (fun a h => (mem_erase.mp (c2 a h)).1),
      filter_eq_empty_iff.mpr (fun {a} h => not_not.mpr (dP a h)), union_empty]
  · exact filter_eq_self.mpr fun a h => (mem_erase.mp (c3 a h)).1
  · exact fun a h => erase_subset _ _ (b1 a h)

/-- The selection is realizable in the extension field used by the graphs. -/
theorem finite_field_realisation :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K), Fintype.card F = 17 ∧ Module.finrank F K = 4 ∧
      Nonempty (Realisation K) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let F := GaloisField 17 1
  let : Fintype F := Fintype.ofFinite F
  let K := FiniteField.Extension F 17 4
  let : Fintype K := Fintype.ofFinite K
  have hF : Fintype.card F = 17 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 17 1 (by decide), pow_one]
  have hK : Module.finrank F K = 4 := FiniteField.finrank_extension F 17 4
  refine ⟨F,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hF,hK,exists_realisation K ?_⟩
  rw [Module.card_eq_pow_finrank (K := F), hK, hF]

#print axioms MixedSelection.finite_field_realisation

end
end MixedSelection
