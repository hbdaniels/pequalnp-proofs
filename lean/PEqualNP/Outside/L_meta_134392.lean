import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134392_aux

theorem PEqualNP.Outside.L_meta_134392 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230381219662831616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134392_aux.witness (by decide +kernel)
