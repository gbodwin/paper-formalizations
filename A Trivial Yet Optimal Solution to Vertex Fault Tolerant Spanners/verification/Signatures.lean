import VFTSpanners
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if (`VFTSpanners).isPrefixOf name && !name.isInternal && info.isTheorem then
      IO.println s!"{name} {repr info.type}"
