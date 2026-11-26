import MixedRootCriterion
import Conjectures.CaioloFerroniHoster

/-! Flags and the actual rank-five dual polynomials for a selection of arbitrary
admissible blocks of shape (4,1) in dimension eight over the seventeen-element
field. The underlying block construction and hyperplane replacement theorem
are from the Davis project's pinned Lean development. -/
noncomputable section

namespace MixedFlagBridge
open CaioloFerroniHoster Finset Submodule Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000

/-- Kernel-reducible version of the product count, using the closed binomial recursion. -/
def initialSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => initialSum f j + f j

theorem range_initialSum (k : ℕ) (f : ℕ → ℕ) : ∑ i ∈ range k, f i = initialSum f k := by
  induction k with
  | zero => simp [initialSum]
  | succ k ih => rw [sum_range_succ, initialSum, ih]

def quickFlag (d m : ℕ) : List ℕ → ℕ
  | [] => 1
  | r::s => initialSum (fun i =>
      CaioloFerroniHoster.gaussian 17 d i * MixedCertificate.binom m (r-i) * quickFlag i (r-i) s) (r+1)

theorem choose_quick (m k : ℕ) : m.choose k = MixedCertificate.binom m k := by
  induction k with
  | zero => simp [MixedCertificate.binom]
  | succ k ih =>
    rw [MixedCertificate.binom, ← ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

theorem product_quick (d m : ℕ) (s : List ℕ) :
    productFlag (17 : ℕ) d m s = quickFlag d m s := by
  induction s generalizing d m with
  | nil => rfl
  | cons r s ih => simp only [productFlag, quickFlag, choose_quick, ih, Nat.cast_id, range_initialSum]

def selectedFlag (m b : ℕ) (s : List ℕ) : ℤ :=
  match s with
  | 4 :: t => (quickFlag 8 m (4::t) : ℤ) + (b : ℤ) * (quickFlag 4 1 t - (quickFlag 4 1 (4::t) : ℤ))
  | other => quickFlag 8 m other

variable {F V X B : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Finite V] [Fintype X] [Fintype B]
variable (g : Blocks (F:=F) (V:=V) (X:=X) B)
variable (q : Fintype.card F = 17) (n : Module.finrank F V = 8)
variable (dim : ∀ b, Module.finrank F (g.frame b).1 = 4)
variable (mark : ∀ b, (g.frame b).2.card = 1)

include q n dim mark

theorem flagsFromGeometry (s : List ℕ) (hs : ∀ i ∈ s, i ≤ 4)
    (ht : ∀ i ∈ s.tail, i ≤ 3) :
    ((Nat.card (FlatFlag (coalescedMatroid g) Set.univ s) : ℕ) : ℤ) =
      selectedFlag (Fintype.card X) (Fintype.card B) s := by
  let A : Frame F V X := topFrame
  have dimA : Module.finrank F A.1 = 8 := (finrank_top _ _).trans n
  have cardA : A.2.card = Fintype.card X := Finset.card_univ
  cases s with
  | nil => change ((Nat.card PUnit : ℕ) : ℤ) = 1; simp
  | cons r s =>
    by_cases h4 : r = 4
    · subst r
      have cover (b : B) : Nonempty (FrameLayer (g.frame b) 4) := by
        refine ⟨⟨((g.frame b).1,∅), ⟨le_rfl,empty_subset _⟩, ?_⟩⟩
        simp [frameRank, dim b]
      have total (t : List ℕ) : Nat.card (Σ b : B, FrameFlag (g.frame b) t) =
          Fintype.card B * quickFlag 4 1 t := by
        rw [Nat.card_sigma]
        simp only [card_frameFlag, dim, mark, q, product_quick, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      have eqn := hyperplane_replacement_count g cover s ht
      rw [total, total, card_frameFlag, dimA, cardA, q, product_quick, carrier_topFrame] at eqn
      have eqn' := congrArg (fun z : ℕ => (z : ℤ)) eqn
      push_cast at eqn'
      change _ = (_ : ℤ) + _ * (_ - _)
      linear_combination eqn'
    · have hl : ∀ i ∈ r::s, i ≤ 3 := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · have := hs _ (List.mem_cons_self ..); omega
        · exact ht i hi
      have h := card_lowFlatFlag g A (r::s) hl
      rw [dimA, cardA, q, product_quick, show carrier A = Set.univ from carrier_topFrame] at h
      rw [h]
      cases r with
      | zero => rfl
      | succ r => cases r with
        | zero => rfl
        | succ r => cases r with
          | zero => rfl
          | succ r => cases r with
            | zero => rfl
            | succ r => cases r with
              | zero => contradiction
              | succ r => rfl

theorem actualFlag (s : List ℕ) (hs : s ∈ ranks) :
    matroidFlag (coalescedMatroid g) s = (selectedFlag (Fintype.card X) (Fintype.card B) s : ℝ) := by
  rw [matroidFlag, coalescedMatroid_ground]
  have e := flagsFromGeometry g q n dim mark s
  have valid : (∀ i ∈ s, i ≤ 4) ∧ (∀ i ∈ s.tail, i ≤ 3) := by
    simp [ranks, signedSublists] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact_mod_cast e valid.1 valid.2

omit q n dim mark in
private theorem map_beta {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (f : List ℕ → R) (s : List ℕ) :
    beta (fun t => φ (f t)) s = φ (beta f s) := by
  simp [beta, map_list_sum, List.map_map, Function.comp_def]

def actualTriple (m b bound : ℕ) : ℤ × ℤ × ℤ :=
  let f := selectedFlag m b
  if bound = 3 then (gammaZero f, gammaOne f, gammaTwo f)
  else (gammaZero f, gammaOneAug f, gammaTwoAug f)

theorem actualPolynomials :
    matroidDualChow (coalescedMatroid g) =
      MixedRootCriterion.H (actualTriple (Fintype.card X) (Fintype.card B) 3) ∧
    matroidDualAugmented (coalescedMatroid g) =
      MixedRootCriterion.F (actualTriple (Fintype.card X) (Fintype.card B) 4) := by
  let φ : ℤ →+* ℝ[X] := Polynomial.C.comp (Int.castRingHom ℝ)
  let f := selectedFlag (Fintype.card X) (Fintype.card B)
  have eqF (s : List ℕ) (hs : s ∈ ranks) : C (matroidFlag (coalescedMatroid g) s) = φ (f s) := by
    rw [actualFlag g q n dim mark s hs]
    rfl
  have eh : matroidDualChow (coalescedMatroid g) = dualChow (fun t => φ (f t)) Polynomial.X := by
    unfold matroidDualChow dualChow
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    exact congrArg (· * _) (eqF s hs)
  have ef : matroidDualAugmented (coalescedMatroid g) = dualRightAugmented (fun t => φ (f t)) Polynomial.X := by
    unfold matroidDualAugmented dualRightAugmented
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    exact congrArg (· * _) (eqF s hs)
  have z : gammaZero (fun t => φ (f t)) = φ (gammaZero f) := map_beta φ f _
  have o : gammaOne (fun t => φ (f t)) = φ (gammaOne f) := by simp only [gammaOne, map_beta, map_add]
  have t : gammaTwo (fun t => φ (f t)) = φ (gammaTwo f) := map_beta φ f _
  have oa : gammaOneAug (fun t => φ (f t)) = φ (gammaOneAug f) := by
    simp only [gammaOneAug, o, map_beta, map_add]
  have ta : gammaTwoAug (fun t => φ (f t)) = φ (gammaTwoAug f) := by
    simp only [gammaTwoAug, t, map_beta, map_add]
  rw [eh, ef, dualChow_gamma, dualRightAugmented_gamma, z, o, t, oa, ta]
  exact ⟨rfl, rfl⟩

open MixedCertificate in
def supported (m b : ℕ) : Prop :=
  (m,b) ∈ [(markersFirst, blocksBefore), (markersBefore, blocksBefore),
             (markersAfter, blocksAfter), (markersLast, blocksAfter)]

omit q n dim mark in
theorem fourNumericalRows {m b : ℕ} (hr : supported m b) :
    actualTriple m b 3 = MixedCertificate.triple m b 3 ∧
    actualTriple m b 4 = MixedCertificate.triple m b 4 := by
  simp only [supported, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | rw [MixedCertificate.firstH,MixedCertificate.firstF] | rw [MixedCertificate.beforeH,MixedCertificate.beforeF] | rw [MixedCertificate.afterH,MixedCertificate.afterF] | rw [MixedCertificate.lastH,MixedCertificate.lastF]
  all_goals decide +kernel

omit q n dim mark in
open MixedCertificate MixedRootCriterion in
theorem numericalCriteria {m b : ℕ} (hr : supported m b) :
    ((H (triple m b 3)).Splits ↔ m = markersFirst ∨ m = markersAfter) ∧
    ((MixedRootCriterion.F (triple m b 4)).Splits ↔ m = markersFirst ∨ m = markersBefore) := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := deletionChain
  simp only [supported, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [p1,p2]; decide
  · simp only [p3,p4]; decide
  · simp only [p5,p6]; decide
  · simp only [p7,p8]; decide

open MixedCertificate in
/-- Actual rank-five dual characteristic-kernel polynomials, conditional only on
the two finite cardinalities and the admissible block shapes in this geometry. -/
theorem matroidSplitsAtRow {m b : ℕ} (hx : Fintype.card X = m) (hb : Fintype.card B = b)
    (hr : supported m b) :
    ((matroidDualChow (coalescedMatroid g)).Splits ↔ m = markersFirst ∨ m = markersAfter) ∧
    ((matroidDualAugmented (coalescedMatroid g)).Splits ↔ m = markersFirst ∨ m = markersBefore) := by
  obtain ⟨e1,e2⟩ := actualPolynomials g q n dim mark
  obtain ⟨t1,t2⟩ := fourNumericalRows hr
  rw [e1, e2, hx, hb, t1, t2]
  exact numericalCriteria hr

#print axioms flagsFromGeometry
#print axioms matroidSplitsAtRow

end MixedFlagBridge
