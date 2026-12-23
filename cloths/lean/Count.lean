import Cloth.Defs
/-- `count m n` prints `s m n`, by listing all cloths and testing each: the definitions, run as a program. -/
def main (args : List String) : IO Unit := do
  match args.map String.toNat! with
  | [m, n] => IO.println s!"s {m} {n} = {Cloth.s m n}"
  | _ => IO.println "usage: count m n"
