import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142520_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_142520_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142520 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289301307761348559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142520_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142520_aux.witness], by decide, ?_⟩
  decide +kernel
