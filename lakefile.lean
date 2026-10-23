import Lake
open Lake DSL

package «WolframRule30Challenge» where
  version := v!"0.1.0"
  moreLeanArgs := #[
    "-Dlinter.unusedSimpArgs=false",
    "-Dweak.linter.unusedTactic=false",
    "-Dweak.linter.unreachableTactic=false",
    "-DcheckBinderAnnotations=false"
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib «WolframRule30Challenge» where
  srcDir := "lean-src"
  roots := #[
    `Rule30Challenge
  ]
