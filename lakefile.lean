import Lake
open Lake DSL

package teorema_3938_cierregrid3b where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema3938CierreGrid3B where
  roots := #[`Teorema3938CierreGrid3B]

lean_lib Teorema3938CierreGrid3BVerificado where
  roots := #[`Teorema3938CierreGrid3BVerificado]
