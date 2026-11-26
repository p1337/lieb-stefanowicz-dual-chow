import Std

/-!
  Numerical certificate for the four rank-five matroids in a three-deletion chain
  in the accompanying note. All rank sets are stored in descending order.
  The geometric interpretation of the flag counts and the use of the
  Caiolo–Ferroni–Hoster gamma expansion are justified in the note.
  No external algebra system or native-decide oracle is used.
-/

namespace MixedCertificate

/-- The ordinary binomial coefficient; only lower arguments up to four occur. -/
def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binom n k * (n - k) / (k + 1)

/-- Number of k-subspaces in dimension n over F₁₇. -/
def gaussian (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => gaussian n k * (17 ^ (n - k) - 1) / (17 ^ (k + 1) - 1)

/-- Product-lattice flags by the largest marked rank. -/
def productFlags (d t : Nat) : List Nat → Nat
  | [] => 1
  | s :: lower =>
      ((List.range (min d s + 1)).map (fun i =>
        gaussian d i * binom t (s - i) * productFlags i (s - i) lower)).sum

/-- Start in the product and correct chains ending in a coalesced hyperplane. -/
def alpha (markers blocks : Nat) (ranks : List Nat) : Int :=
  let ambient : Int := productFlags 8 markers ranks
  match ranks with
  | 4 :: rest =>
      let added : Int := productFlags 4 1 rest
      let replaced : Int := productFlags 4 0 rest + gaussian 4 3 * productFlags 3 1 rest
      ambient + (blocks : Int) * (added - replaced)
  | _ => ambient

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tails := subsets xs
    tails ++ tails.map (x :: ·)

/-- Inclusion-exclusion on subsets of ranks. -/
def flagH (markers blocks : Nat) (ranks : List Nat) : Int :=
  ((subsets ranks).map (fun selected =>
     let a := alpha markers blocks selected
     if (ranks.length - selected.length) % 2 = 0 then a else -a)).sum

/-- For decreasing lists, successive selected ranks must be at least two apart. -/
def stable : List Nat → Bool
  | [] | [_] => true
  | b :: a :: rest => decide (a + 1 < b) && stable (a :: rest)

/-- Rank 5 gamma expansion. The upper bound is 3 for H and 4 for F. -/
def gamma (markers blocks bound degree : Nat) : Int :=
  let ranks := [4, 3, 2, 1]
  let allowed := ranks.filter (· ≤ bound)
  let summands := (subsets allowed).filter (fun s => s.length == degree && stable s)
  (summands.map (fun s => flagH markers blocks (ranks.filter (fun i => !s.contains i)))).sum

def triple (markers blocks bound : Nat) : Int × Int × Int :=
  (gamma markers blocks bound 0, gamma markers blocks bound 1, gamma markers blocks bound 2)

def disc (g : Int × Int × Int) : Int := g.2.1 ^ 2 - 4 * g.1 * g.2.2

def markersFirst : Nat := 72617
def markersLast : Nat := 72614
def markersBefore : Nat := 72616
def blocksBefore : Nat := 42184423653169000000
def markersAfter : Nat := 72615
def blocksAfter : Nat := 42183847089113000000
def distinguishedBlocks : Nat := 576564056000000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem feasible :
    markersFirst = markersBefore + 1 ∧ markersBefore = markersAfter + 1 ∧
    markersAfter = markersLast + 1 ∧ markersFirst ≤ 17^4 ∧
    blocksBefore = blocksAfter + distinguishedBlocks ∧
    distinguishedBlocks ≤ 17^12 ∧ blocksAfter ≤ markersLast * 17^12 := by decide

theorem firstH : triple markersFirst blocksBefore 3 =
    (1351234924276835541818544948, 599440018499641373798160427, 66473750148515329605682813) := rfl

theorem firstF : triple markersFirst blocksBefore 4 =
    (1351234924276835541818544948, 599455783446473090957548027, 66477246790450398019739862) := rfl

theorem lastH : triple markersLast blocksAfter 3 =
    (1351201546354575905271635683, 599323349894898537334640996, 66464954342072741936456523) := rfl

theorem lastF : triple markersLast blocksAfter 4 =
    (1351201546354575905271635683, 599339114809954807396459282, 66468450916539831454963396) := rfl

theorem beforeH : triple markersBefore blocksBefore 3 =
    (1351219159340595640794404573, 599385730441438373847871065, 66470204218360340529422429) := rfl

theorem beforeF : triple markersBefore blocksBefore 4 =
    (1351219159340595640794404573, 599401495377678274872011440, 66473700837806080900732935) := rfl

theorem afterH : triple markersAfter blocksAfter 3 =
    (1351217311269632175333453969, 599377637799593341820241918, 66468500225943385259776089) := rfl

theorem afterF : triple markersAfter blocksAfter 4 =
    (1351217311269632175333453969, 599393402725241427145192522, 66471996822899799332569871) := rfl

theorem discriminants :
    disc (triple markersFirst blocksBefore 3) = 41724785544805449291172790347633035979282542507433 ∧
    disc (triple markersFirst blocksBefore 4) = 41726175317833344862937455675678514354642754324025 ∧
    disc (triple markersBefore blocksBefore 3) = -3705669841922601219394831842440081721237043 ∧
    disc (triple markersBefore blocksBefore 4) = 3722547226840344239041598214698661028026580 ∧
    disc (triple markersAfter blocksAfter 3) = 56523866097549371245832707059604848330929760 ∧
    disc (triple markersAfter blocksAfter 4) = -56505339613086963664495006624694941374351512 ∧
    disc (triple markersLast blocksAfter 3) = -41718612336913792669308827920255516651400695768820 ∧
    disc (triple markersLast blocksAfter 4) = -41720107707203606949557625322660341671872965882348 := by
  rw [firstH, firstF, beforeH, beforeF, afterH, afterF, lastH, lastF]
  decide

def positiveCoefficients (g : Int × Int × Int) : Prop := 0 < g.1 ∧ 0 < g.2.1 ∧ 0 < g.2.2

theorem allCoefficientsPositive :
    positiveCoefficients (triple markersFirst blocksBefore 3) ∧
    positiveCoefficients (triple markersFirst blocksBefore 4) ∧
    positiveCoefficients (triple markersBefore blocksBefore 3) ∧
    positiveCoefficients (triple markersBefore blocksBefore 4) ∧
    positiveCoefficients (triple markersAfter blocksAfter 3) ∧
    positiveCoefficients (triple markersAfter blocksAfter 4) ∧
    positiveCoefficients (triple markersLast blocksAfter 3) ∧
    positiveCoefficients (triple markersLast blocksAfter 4) := by
  rw [firstH, firstF, beforeH, beforeF, afterH, afterF, lastH, lastF]
  unfold positiveCoefficients
  decide

theorem signs :
    0 < disc (triple markersFirst blocksBefore 3) ∧
    0 < disc (triple markersFirst blocksBefore 4) ∧
    disc (triple markersBefore blocksBefore 3) < 0 ∧
    0 < disc (triple markersBefore blocksBefore 4) ∧
    0 < disc (triple markersAfter blocksAfter 3) ∧
    disc (triple markersAfter blocksAfter 4) < 0 ∧
    disc (triple markersLast blocksAfter 3) < 0 ∧
    disc (triple markersLast blocksAfter 4) < 0 := by
  rw [firstH, firstF, beforeH, beforeF, afterH, afterF, lastH, lastF]
  decide

#print axioms feasible
#print axioms allCoefficientsPositive
#print axioms discriminants
#print axioms signs

end MixedCertificate
