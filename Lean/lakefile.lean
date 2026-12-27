import Lake
open Lake DSL

package "Rot13" where
  version := v!"0.1.0"

@[default_target]
lean_exe "rot13" where
  root := `Main
