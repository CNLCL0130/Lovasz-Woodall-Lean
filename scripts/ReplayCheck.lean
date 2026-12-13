import Lean
import Lean.Replay

open Lean

/-- Replay all declarations introduced beyond Std into a separate environment.
    Reject new axioms in the safe declarations and check the final declarations exist after replay. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modName := (args.headD "LovaszWoodall").toName
  let base ← importModules #[{ module := `Std }] {}
  let full ← importModules #[{ module := modName }] {}
  let mut delta : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut skipped := 0
  for (n, ci) in full.constants do
    if !base.contains n then
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      match ci with
      | .axiomInfo _ => throw <| IO.userError s!"New axiom {n}"
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      delta := delta.insert n ci
  IO.println s!"Module {modName}, safe declarations beyond Std {delta.size}, theorem declarations {thms}, new safe axioms 0"
  IO.println s!"Unsafe or partial declarations excluded by Lean replay {skipped}"
  -- Replay one module at a time. Fresh elaboration state avoids collisions
  -- between private user names from distinct compilation units.
  let mut checked := base
  let mut count := 0
  for mod in full.header.moduleData do
    let mut block : Std.HashMap Name ConstantInfo := {}
    for n in mod.constNames do
      if let some ci := delta[n]? then
        unless (checked.toKernelEnv.find? n).isSome do block := block.insert n ci
    if !block.isEmpty then
      let next ← Environment.replay block checked
      checked := Environment.ofKernelEnv next.toKernelEnv
      count := count + 1
  for (n, _) in delta do
    unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Not replayed {n}"
  IO.println s!"Replayed {count} modules"
  if modName == `LovaszWoodall then
    for n in [`LW.remaining_verified, `LW.structure_verified, `LW.short_verified,
        `LW.endpoint_verified, `LW.kawarabayashi_verified, `LW.main_verified,
        `LW.direct_verified, `LW.result_verified, `LW.Paper.main,
        `LW.Paper.kawarabayashi, `LW.Paper.lovasz_woodall] do
      unless (checked.toKernelEnv.find? n).isSome && !base.contains n do
        throw <| IO.userError s!"Missing declaration {n}"
      IO.println s!"Replayed {n}"
  IO.println "Lean kernel replay passed."
