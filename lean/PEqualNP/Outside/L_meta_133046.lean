import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133046_aux

theorem PEqualNP.Outside.L_meta_133046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14745243271761559569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133046_aux.witness (by decide +kernel)
