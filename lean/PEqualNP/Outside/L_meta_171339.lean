import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171339 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470850235130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨{ gates := [{ op := .or, inputs := [2, 5] }, { op := .or, inputs := [0, 6] }, { op := .and, inputs := [4, 6] }, { op := .not, inputs := [8] }, { op := .and, inputs := [9, 7] }], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
