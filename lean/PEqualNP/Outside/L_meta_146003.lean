import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146003 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757432784955943594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨{ gates := [{ op := .not, inputs := [4] }, { op := .and, inputs := [0, 6] }, { op := .and, inputs := [1, 5] }, { op := .or, inputs := [7, 8] }], output := 9 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
