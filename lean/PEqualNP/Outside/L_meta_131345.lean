import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131345_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def ext (C : Circuit) : Circuit := relabel 6 8 (Fin.castAdd 2) C

theorem ext_fan (C : Circuit) (h : FanInTwo C) : FanInTwo (ext C) := by
  intro g hg
  simp only [ext, relabel, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := h g0 hg0
  exact ⟨h1, by simpa [relGate] using h2⟩

theorem ext_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (ext C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount
  simp only [ext, relabel, List.filter_map, List.length_map]
  rfl

theorem ext_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((ext C).wires (List.ofFn x ++ [false, true])).getD (ext C).output false =
      C.eval (List.ofFn x) := by
  let y : Fin 8 → Bool := Fin.append x ![false, true]
  have hy : List.ofFn y = List.ofFn x ++ [false, true] := by
    simp only [y, List.ofFn_fin_append]; rfl
  have hyx : y ∘ Fin.castAdd 2 = x := by
    funext i; simp [y]
  have hR := rel_fold 6 8 (Fin.castAdd 2) C.gates _ _ (rel_init 6 8 (Fin.castAdd 2) y)
  rw [hyx, hy] at hR
  exact hR.2.2 C.output

def pt (p : Nat) : Fin 6 → Bool := fun i => p.testBit i

end PEqualNP.Outside.L_meta_131345_aux

open PEqualNP.Outside.L_meta_131345_aux
theorem PEqualNP.Outside.L_meta_131345 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (5497310791714103050 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hfan hev
  obtain ⟨h, hmono, hbound, hstrict⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (ext C) (ext_fan C hfan)
  have val : ∀ p, ((ext C).wires (List.ofFn (pt p) ++ [false, true])).getD (ext C).output false =
      (5497310791714103050 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (pt p)) := by
    intro p; rw [ext_eval, hev]
  have i11 : PEqualNP.MetaComplexity.tableIndex (pt 11) = 11 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six]; decide
  have i27 : PEqualNP.MetaComplexity.tableIndex (pt 27) = 27 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six]; decide
  have i59 : PEqualNP.MetaComplexity.tableIndex (pt 59) = 59 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six]; decide
  have i63 : PEqualNP.MetaComplexity.tableIndex (pt 63) = 63 := by
    simp [PEqualNP.MetaComplexity.tableIndex, pt, Fin.sum_univ_six]; decide
  have v11 := val 11
  have v27 := val 27
  have v59 := val 59
  have v63 := val 63
  rw [i11] at v11; rw [i27] at v27; rw [i59] at v59; rw [i63] at v63
  have b11 : (5497310791714103050 : Nat).testBit 11 = true := by decide
  have b27 : (5497310791714103050 : Nat).testBit 27 = false := by decide
  have b59 : (5497310791714103050 : Nat).testBit 59 = true := by decide
  have b63 : (5497310791714103050 : Nat).testBit 63 = false := by decide
  have l1 : pt 11 ≤ pt 27 := fun i => by fin_cases i <;> decide
  have l2 : pt 27 ≤ pt 59 := fun i => by fin_cases i <;> decide
  have l3 : pt 59 ≤ pt 63 := fun i => by fin_cases i <;> decide
  have s1 : h (pt 11) < h (pt 27) := by
    rcases lt_or_eq_of_le (hmono l1) with hl | he
    · exact hl
    · have := hstrict _ _ l1 he (ext C).output (by rw [v11, b11])
      rw [v27, b27] at this; exact absurd this (by decide)
  have s2 : h (pt 27) ≤ h (pt 59) := hmono l2
  have s3 : h (pt 59) < h (pt 63) := by
    rcases lt_or_eq_of_le (hmono l3) with hl | he
    · exact hl
    · have := hstrict _ _ l3 he (ext C).output (by rw [v59, b59])
      rw [v63, b63] at this; exact absurd this (by decide)
  have hb := hbound (pt 63)
  rw [ext_notCount] at hb
  by_contra hlt
  push Not at hlt
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
