import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_142336_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (362263857093608719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_142336_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142336_aux.witness], by decide, ?_⟩
  decide +kernel
