import Lake
open Lake DSL

package «Rule30Formal» where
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
lean_lib «Rule30Formal» where
  srcDir := "."
  roots := #[
    `Rule30.Basic,
    `Rule30.LightCone,
    `Rule30.SidewaysEvolution,
    `Rule30.NonPeriodicity
  ]
