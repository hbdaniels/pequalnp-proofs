import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_146347_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146347 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18161891401507012608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146347_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146347_aux.witness], by decide, ?_⟩
  decide +kernel
