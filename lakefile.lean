import Lake
open Lake DSL

package «erdos-107-happy-ending-chirotope-barriers» where

@[default_target]
lean_lib «HappyEndingChirotope» where
  srcDir := "lean"
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «HappyEndingCerts» where
  srcDir := "lean"
  moreLeanArgs := #["-DwarningAsError=true"]
