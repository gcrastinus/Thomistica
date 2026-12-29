import Lean
import Thomistica.Basic

/-
# Declaring a vocabulary

`vocabulum Voc := homo, animal, lapis` declares a type `Voc` of simple terms with constructors
`Voc.homo`, … and, for each, a term `homo : Trm Voc` ready for use in propositions.
-/

namespace Thomistica

open Lean in
/-- Declare a vocabulary of simple terms. -/
macro "vocabulum " T:ident " := " ns:ident,+ : command => do
  let names : Array Ident := ns.getElems
  let ctors ← names.mapM fun n => `(Lean.Parser.Command.ctor| | $n:ident)
  let ind ← `(inductive $T:ident where $ctors* deriving DecidableEq, Repr)
  let defs ← names.mapM fun (n : Ident) => do
    let c : Ident := mkIdentFrom n (T.getId ++ n.getId)
    `(@[reducible] def $n:ident : Thomistica.Trm $T := Thomistica.Trm.atom $c)
  return ⟨mkNullNode (#[ind.raw] ++ defs.map (·.raw))⟩

end Thomistica
