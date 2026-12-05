import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_151040_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151040 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424507211230281472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_151040_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151040_aux.witness], by decide, ?_⟩
  decide +kernel
