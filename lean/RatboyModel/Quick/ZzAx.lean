import RatboyModel.Quick.BehindNext
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command

partial def walk (n : Name) : StateT (NameSet × Array String) CommandElabM Unit := do
  if (← get).1.contains n then return
  modify fun s => (s.1.insert n, s.2)
  let env ← getEnv
  let some ci := env.find? n | return
  for u in ci.getUsedConstantsAsSet.toList do
    let ax ← liftCoreM <| collectAxioms u
    if ax.contains ``Classical.choice then
      if (`Ratboy).isPrefixOf u || u.toString.startsWith "_private.Ratboy" then walk u
      else modify fun s => (s.1, s.2.push s!"{n} <- {u}")

elab "#why " d:ident : command => do
  let (_, s) ← (walk d.getId).run ({}, #[])
  logInfo (String.intercalate "\n" (s.2.toList.take 25))

#why Ratboy.Quick.Behind.next_event_sound
#why Ratboy.Quick.Behind.flushed_eq_run_t
#why Ratboy.Quick.Timer.until_overflow_spec
