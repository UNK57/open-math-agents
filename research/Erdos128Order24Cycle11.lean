import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
For the order-24 sparse-half problem, an induced 11-cycle and an independent
9-set give five possible incidence patterns when every cycle vertex has at
least four neighbors in the independent set. The rows below encode the
cycle neighborhoods of the nine independent vertices. A mask uses one bit
per vertex.

The certificate checks every possible set of neighbors of one additional
outside vertex, allowing all its edges to the cycle that triangle-freeness
permits. Removing any of those permitted edges preserves the witness.
-/

namespace Erdos128Order24Cycle11

structure IncidenceCase where
  rows : List Nat
  witnesses : List (Nat × Nat)

def cases : List IncidenceCase :=
  [⟨[341, 681, 1362, 677, 1354, 661, 1322, 597, 1194],
     [(1386, 171), (725, 342), (2047, 0)]⟩,
   ⟨[682, 1364, 681, 1362, 677, 1354, 661, 1322, 85],
     [(685, 426), (1370, 341), (2047, 0)]⟩,
   ⟨[682, 1364, 681, 1362, 677, 1354, 1322, 597, 149],
     [(1370, 405), (681, 490), (2047, 0)]⟩,
   ⟨[682, 1364, 681, 1362, 1354, 661, 1322, 597, 165],
     [(1370, 421), (685, 218), (2047, 0)]⟩,
   ⟨[682, 1364, 681, 1362, 1354, 661, 597, 1194, 293],
     [(2047, 0), (682, 378), (1362, 485), (597, 413)]⟩]

def selected (n mask : Nat) : List Nat :=
  (List.range n).filter mask.testBit

def permittedCycleNeighbor (rows : List Nat) (extraNeighbors j : Nat) : Bool :=
  (selected 9 extraNeighbors).all (fun i => !(rows[i]!).testBit j)

def edgeCount (rows : List Nat) (extraNeighbors cycleMask independentMask : Nat) : Nat :=
  let cycle := selected 11 cycleMask
  let independent := selected 9 independentMask
  (cycle.filter (fun i => cycleMask.testBit ((i + 1) % 11))).length +
    (independent.map (fun i => (cycle.filter (rows[i]!).testBit).length)).sum +
    (independent.filter extraNeighbors.testBit).length +
    (cycle.filter (permittedCycleNeighbor rows extraNeighbors)).length

def witnessValid (core : IncidenceCase) (extraNeighbors : Nat) (masks : Nat × Nat) : Bool :=
  decide ((selected 11 masks.1).length + (selected 9 masks.2).length = 11 ∧
    edgeCount core.rows extraNeighbors masks.1 masks.2 ≤ 11)

def caseValid (core : IncidenceCase) : Bool :=
  (List.range 512).all (fun extraNeighbors =>
    if 4 ≤ (selected 9 extraNeighbors).length then
      core.witnesses.any (witnessValid core extraNeighbors)
    else true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem computed_certificate : cases.all caseValid = true := by
  decide +kernel

/-- In each of the five incidence patterns, every extra crossing mask
has a 12-vertex witness even when every permissible cycle edge is present. -/
theorem has_sparse_half (core : IncidenceCase) (hc : core ∈ cases)
    (extraNeighbors : Nat) (hb : extraNeighbors < 512)
    (hdeg : 4 ≤ (selected 9 extraNeighbors).length) :
    ∃ masks ∈ core.witnesses,
      (selected 11 masks.1).length + (selected 9 masks.2).length = 11 ∧
      edgeCount core.rows extraNeighbors masks.1 masks.2 ≤ 11 := by
  have hcase := List.all_eq_true.mp computed_certificate core hc
  have hmask := List.all_eq_true.mp hcase extraNeighbors (List.mem_range.mpr hb)
  simp only [if_pos hdeg] at hmask
  obtain ⟨masks, hm, hv⟩ := List.any_eq_true.mp hmask
  exact ⟨masks, hm, of_decide_eq_true hv⟩

def independentCycleMask (mask : Nat) : Bool :=
  (selected 11 mask).all (fun i => !mask.testBit ((i + 1) % 11))

def relabelMask (mask : Nat) (move : Nat × Bool) : Nat :=
  ((selected 11 mask).map (fun i =>
    2 ^ ((if move.2 then 11 + move.1 - i else i + move.1) % 11))).sum

def cycleMoves : List (Nat × Bool) :=
  (List.range 11).flatMap (fun i => [(i, false), (i, true)])

def exceptionalRows : List Nat := [85, 149, 165, 293]

def classificationCheck (mask : Nat) : Bool :=
  if (selected 11 mask).length = 4 ∧ independentCycleMask mask = true then
    cycleMoves.any (fun move => exceptionalRows.contains (relabelMask mask move))
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem computed_classification : (List.range 2048).all classificationCheck = true := by
  decide +kernel

/-- Every independent four-subset of the 11-cycle can be rotated or
reflected to one of the four exceptional rows used in the certificate. -/
theorem exceptional_row_representatives (mask : Nat) (hmask : mask < 2048)
    (hsize : (selected 11 mask).length = 4) (hInd : independentCycleMask mask = true) :
    ∃ move ∈ cycleMoves, exceptionalRows.contains (relabelMask mask move) = true := by
  have h := List.all_eq_true.mp computed_classification mask (List.mem_range.mpr hmask)
  change (if (selected 11 mask).length = 4 ∧ independentCycleMask mask = true then
      cycleMoves.any (fun move => exceptionalRows.contains (relabelMask mask move))
    else true) = true at h
  rw [if_pos ⟨hsize, hInd⟩] at h
  exact List.any_eq_true.mp h

open scoped BigOperators

/-- Incidences contributed by the five-vertex row types. A row starting
at i consists of i, i+2, i+4, i+6 and i+8. -/
def columnTotals (counts : Fin 11 → ℤ) (i : Fin 11) : ℤ :=
  counts i + counts (i + 9) + counts (i + 7) + counts (i + 5) + counts (i + 3)

theorem column_difference (counts : Fin 11 → ℤ) (i : Fin 11) :
    columnTotals counts i - columnTotals counts (i + 9) = counts i - counts (i + 1) := by
  simp only [columnTotals, add_assoc,
    show (9 + 9 : Fin 11) = 7 by decide,
    show (9 + 7 : Fin 11) = 5 by decide,
    show (9 + 5 : Fin 11) = 3 by decide,
    show (9 + 3 : Fin 11) = 1 by decide]
  ring

/-- Given the column totals and total number of rows, the multiplicities
of the five-vertex row types are determined uniquely. -/
theorem column_totals_determine_counts (a b : Fin 11 → ℤ)
    (hcol : ∀ i, columnTotals a i = columnTotals b i)
    (hcount : (∑ i, a i) = ∑ i, b i) : a = b := by
  let d (i : Fin 11) := a i - b i
  have hStep (i : Fin 11) : d (i + 1) = d i := by
    have h : a i - a (i + 1) = b i - b (i + 1) := by
      rw [← column_difference, hcol i, hcol (i + 9), column_difference]
    dsimp only [d]
    linarith
  have hConstNat (n : Nat) (hn : n < 11) : d ⟨n, hn⟩ = d 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n < 11 := by omega
      have hnext : (⟨n, hn'⟩ : Fin 11) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt hn]
      rw [← hnext, hStep, ih hn']
  have hConst (i : Fin 11) : d i = d 0 := hConstNat i.val i.isLt
  have hsum : (∑ i, d i) = 0 := by simpa [d, Finset.sum_sub_distrib] using sub_eq_zero.mpr hcount
  have hvanish : d 0 = 0 := by
    have h : (∑ _i : Fin 11, d 0) = 0 := by
      rw [← Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 11))) => hConst i), hsum]
    norm_num at h
    omega
  funext i
  exact sub_eq_zero.mp ((hConst i).trans hvanish)

end Erdos128Order24Cycle11

#print axioms Erdos128Order24Cycle11.has_sparse_half
#print axioms Erdos128Order24Cycle11.exceptional_row_representatives
#print axioms Erdos128Order24Cycle11.column_totals_determine_counts
