import Lake
open Lake DSL

package «StringTheoryFormalization» where
  srcDir := "."

@[default_target]
lean_lib «StringTheoryFoundation» where
  roots := #[`StringTheoryFoundation]

@[default_target]
lean_lib «DualScaleM24Formalization» where
  roots := #[`DualScaleM24Formalization]

@[default_target]
lean_lib «DoubleFieldTheory» where
  roots := #[`DoubleFieldTheory]

@[default_target]
lean_lib «PaperVerifications» where
  roots := #[`PaperVerifications]
