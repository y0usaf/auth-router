import Lake
open Lake DSL

require tsp from ".." / ".." / "martel" / "packages" / "tsp"
require «bot-tools» from ".." / ".." / "bot-tools"
require martel from ".." / ".." / "martel" / "packages" / "martel"

package authrouter where
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unusedVariables.funArgs, true⟩,
    ⟨`linter.unusedVariables.patternVars, true⟩,
    ⟨`linter.unusedVariables.analyzeTactics, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedRCasesPattern, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.unnecessaryRwa, true⟩,
    ⟨`linter.tactic.unusedName, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`linter.deprecated.arg, true⟩,
    ⟨`linter.deprecated.module, true⟩,
    ⟨`linter.deprecated.options, true⟩,
    ⟨`linter.deprecated.syntax, true⟩,
    ⟨`linter.deprecatedCoercions, true⟩,
    ⟨`linter.constructorNameAsVariable, true⟩,
    ⟨`linter.suspiciousUnexpanderPatterns, true⟩,
    ⟨`linter.ambiguousOpen, true⟩,
    ⟨`linter.checkUnivs, true⟩,
    ⟨`linter.defProp, true⟩,
    ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.omit, true⟩,
    ⟨`linter.loopingSimpArgs, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩,
    ⟨`linter.extra.unusedDecidableInType, true⟩,
    ⟨`linter.extra.dupNamespace, true⟩
  ]

@[default_target]
lean_lib AuthRouter

lean_lib Daemon

@[default_target]
lean_exe parity where
  root := `Parity

lean_lib Router

@[default_target]
target gate pkg : Unit := do
  let roots : Array Lean.Name := #[`AuthRouter, `Router, `Parity]
  let some tools ← findPackageByName? `«bot-tools» | error "there is no bot-tools"
  let checkJob ← tools.fetchTargetJob `jinkiCheck
  let mut modJobs := #[]
  for root in roots do
    let some mod := pkg.findTargetModule? root | error s!"there is no {root}"
    modJobs := modJobs.push (← mod.olean.fetch)
  let env := (← getWorkspace).augmentedEnvVars
  let rootsArg := ",".intercalate (roots.toList.map toString)
  (checkJob.mix (Job.mixArray modJobs)).mapM fun _ => do
    proc {
      cmd := (tools.dir / ".." / "jinki" / ".lake" / "build" / "bin" / "check").toString
      args := #["--in-build", "--repo", ".", "--roots", rootsArg, "--allow", "repo-check.allow",
        "--no-comments", "--no-orphans", "--no-symlinks", "--strict-allow", "--no-unused"]
      cwd := pkg.dir
      env := env
    }
    setTrace BuildTrace.nil

@[default_target]
target «auth-router-lean» pkg : System.FilePath := do
  let some module ← findModule? `Router | error "there is no Router"
  let tools ← [`martel, `«martel-ir-export»].mapM fun tool => do
    let some exe ← findLeanExe? tool | error s!"there is no {tool}"
    exe.exe.fetch
  let env := (← getWorkspace).augmentedEnvVars
  let out := pkg.binDir / "auth-router-lean"
  let gateJob ← gate.fetch
  let olean ← module.olean.fetch
  let parts ← (← (← module.transImports.fetch).await).mapM (·.olean.fetch)
  (gateJob.zipWith (fun _ files => files) (Job.collectList (olean :: tools))).bindM fun files => (Job.collectArray parts).mapM fun _ => do
    buildFileUnlessUpToDate' out do
      createParentDirs out
      let lir := out.toString ++ ".lir"
      proc { cmd := files[2]!.toString, args := #["--module", "Router", "--entry", "main", "-o", lir], env } (quiet := true)
      proc { cmd := files[1]!.toString, args := #["lean-build", lir, "--auto-hooks", "-o", out.toString] } (quiet := true)
      IO.FS.removeFile lir
      proc { cmd := "ln", args := #["-sfn", "auth-router-lean", (pkg.binDir / "crest-auth").toString] }
    pure out
