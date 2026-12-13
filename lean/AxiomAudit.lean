import FanIdentity
import Lean

/-! Audit every public theorem in the imported FanIdentity development.
Each report includes the transitive kernel dependencies of that theorem. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun (acc : List Name) name info =>
    if name.toString.startsWith "FanIdentity." then
      match info with
      | .thmInfo _ => name :: acc
      | _ => acc
    else acc) []
  let names := names.mergeSort fun a b => a.toString ≤ b.toString
  for name in names do
    elabCommand (← `(#print axioms $(mkIdent name)))
