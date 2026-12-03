import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132113_aux

theorem PEqualNP.Outside.L_meta_132113 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (944917359703821564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132113_aux.witness (by decide +kernel)
