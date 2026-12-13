module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public meta import Mathlib.Util.AliasIn

public meta section

open Lean Elab Command Meta

/-- 收集当前文件中生成的各声明在根命名空间中的解析器别名。
其中包括由 `reassoc` 和 `simps` 等属性生成的声明。 -/
private def collectOAIRootAliases (env : Environment) : BaseIO (Array (Name × Name)) := do
  let constants ← env.getLocalConstantInfos
  let mut aliases : Array (Name × Name) := #[]
  for constant in constants do
    match constant.name.components with
    | `OAI :: rest@(_ :: _) =>
      aliases := aliases.push (.fromComponents rest, constant.name)
    | _ => pure ()
  return aliases

private def addOAIRootAliases : CoreM Unit := do
  let aliases ← collectOAIRootAliases (← getEnv)
  modifyEnv fun env => aliases.foldl (fun env (target, source) =>
    addAlias env target source) env

/-- 为最后一个具名声明之后生成的所有声明添加别名。 -/
elab "oai_root_alias_generated" : command => do
  liftCoreM addOAIRootAliases

initialize registerBuiltinAttribute {
    name := `oai_root_alias
    descr := "create a transparent root parser alias for an OAI declaration"
    applicationTime := .afterCompilation
    add := fun
    | src, _, kind => do
      unless kind == .global do
        throwError "The `oai_root_alias` attribute cannot be {kind}."
      if (← toModifiers src).visibility.isPrivate then
        return
      addOAIRootAliases
    }

end
