import OppermannP2.Analytic.VerifiedTarget

open Lean Elab Command

run_cmd do
  let modules := (← getEnv).header.moduleNames
  let project := modules.filter (fun name => name.toString.startsWith "OppermannP2.")
  liftIO <| IO.println s!"loaded={modules.size}, project={project.size}"
  for name in modules do
    liftIO <| IO.println s!"imported\t{name}"

#print axioms OppermannP2.oppermann_p2
