import Std.Sat.CNF.Basic
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
Run Lean's verified LRAT checker on the explicit DIMACS formulas produced
by the local graph search. The checker has a soundness theorem for CNFs.
The graph-to-CNF encoding still requires its separate correctness argument.
-/

open Std.Sat
open Std.Tactic.BVDecide

private def words (line : String) : List String :=
  (line.trimAscii.toString.splitOn " ").filter (· != "")

private def loadGeneratedCNF (path : System.FilePath) : IO (CNF Nat) := do
  let contents ← IO.FS.readFile path
  let lines := contents.splitOn "\n"
  let header :: clauseLines := lines | throw (IO.userError "Missing DIMACS header")
  let ["p", "cnf", variableText, clauseText] := words header
    | throw (IO.userError "Invalid DIMACS header")
  let some variableCount := variableText.toNat? | throw (IO.userError "Invalid variable count")
  let some clauseCount := clauseText.toNat? | throw (IO.userError "Invalid clause count")
  let mut clauses : Array (CNF.Clause Nat) := Array.emptyWithCapacity clauseCount
  for line in clauseLines do
    let tokens := words line
    if tokens.isEmpty then
      continue
    let mut clause : CNF.Clause Nat := []
    let mut terminated := false
    for token in tokens do
      if terminated then
        throw (IO.userError "Tokens after DIMACS clause terminator")
      let some literal := token.toInt? | throw (IO.userError "Invalid DIMACS literal")
      if literal = 0 then
        terminated := true
      else if literal.natAbs ≤ variableCount then
        clause := (literal.natAbs - 1, decide (literal > 0)) :: clause
      else
        throw (IO.userError "DIMACS literal exceeds declared variable count")
    unless terminated do
      throw (IO.userError "Unterminated DIMACS clause")
    clauses := clauses.push clause.reverse
  unless clauses.size = clauseCount do
    throw (IO.userError "DIMACS header and clause count disagree")
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  let [cnfPath, proofPath] := args
    | throw (IO.userError "Usage: lean --run CheckGraphSAT.lean formula.cnf proof.lrat")
  let cnf ← loadGeneratedCNF cnfPath
  let proof ← LRAT.loadLRATProof proofPath
  if LRAT.check proof cnf then
    IO.println s!"Lean LRAT checker accepted {proof.size} steps for {cnf.clauses.size} clauses."
    return 0
  else
    throw (IO.userError "Lean LRAT checker rejected the certificate")
