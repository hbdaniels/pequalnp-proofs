import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 7]⟩], 8⟩

end PEqualNP.Outside.L_meta_141036_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141036 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463693966213375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141036_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141036_aux.witness], by decide, ?_⟩
  decide +kernel
