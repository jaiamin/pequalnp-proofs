import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_29834_aux
open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def SameExcept (a : ℕ) (w w' : List Bool) : Prop :=
  w.length = w'.length ∧
  ∀ i, i ≠ a → w.getD i false = w'.getD i false

def Masked (a b : ℕ) (v : Bool) (g : Gate) : Prop :=
  a ∉ g.inputs ∨
    b ∈ g.inputs ∧ ((g.op = .or ∧ v = true) ∨ (g.op = .and ∧ v = false))

theorem appendSame {a : ℕ} {w w' : List Bool} (h : SameExcept a w w')
    (z : Bool) : SameExcept a (w ++ [z]) (w' ++ [z]) := by
  rcases h with ⟨hl, hv⟩
  refine ⟨by simp [hl], ?_⟩
  intro i hi
  by_cases hin : i < w.length
  · rw [List.getD_append _ _ _ _ hin, List.getD_append _ _ _ _ (by omega)]
    exact hv _ hi
  · rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), hl]

theorem maskedGate {a b : ℕ} {v : Bool} {g : Gate} {w w' : List Bool}
    (h : SameExcept a w w') (hwb : w.getD b false = v)
    (hwb' : w'.getD b false = v) (hg : Masked a b v g) :
    g.op.eval (g.inputs.map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w'.getD i false) := by
  rcases hg with hn | ⟨hb, hor | hand⟩
  · congr 1
    exact List.map_congr_left fun i hi => h.2 i (fun he => hn (he ▸ hi))
  · rcases hor with ⟨hop, rfl⟩
    rw [hop]
    change (g.inputs.map fun i => w.getD i false).any id =
      (g.inputs.map fun i => w'.getD i false).any id
    have hw : (g.inputs.map fun i => w.getD i false).any id = true :=
      List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨b, hb, hwb⟩, rfl⟩
    have hw' : (g.inputs.map fun i => w'.getD i false).any id = true :=
      List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨b, hb, hwb'⟩, rfl⟩
    rw [hw, hw']
  · rcases hand with ⟨hop, rfl⟩
    rw [hop]
    change (g.inputs.map fun i => w.getD i false).all id =
      (g.inputs.map fun i => w'.getD i false).all id
    have hw : (g.inputs.map fun i => w.getD i false).all id = false := by
      cases he : (g.inputs.map fun i => w.getD i false).all id
      · rfl
      · have ha := List.all_eq_true.mp he false (List.mem_map.mpr ⟨b, hb, hwb⟩)
        contradiction
    have hw' : (g.inputs.map fun i => w'.getD i false).all id = false := by
      cases he : (g.inputs.map fun i => w'.getD i false).all id
      · rfl
      · have ha := List.all_eq_true.mp he false (List.mem_map.mpr ⟨b, hb, hwb'⟩)
        contradiction
    rw [hw, hw']

theorem foldSame {a b : ℕ} {v : Bool} {gs : List Gate} {w w' : List Bool}
    (h : SameExcept a w w') (hb : b < w.length)
    (hw : w.getD b false = v) (hw' : w'.getD b false = v)
    (hm : ∀ g ∈ gs, Masked a b v g) :
    SameExcept a (gs.foldl step w) (gs.foldl step w') := by
  induction gs generalizing w w' with
  | nil => exact h
  | cons g gs ih =>
    have he := maskedGate h hw hw' (hm g (by simp))
    have hlen : b < w'.length := by rw [← h.1]; exact hb
    simp only [List.foldl_cons]
    apply ih
    · unfold step
      rw [he]
      exact appendSame h _
    · simp [step]; omega
    · exact (List.getD_append _ _ _ _ hb).trans hw
    · exact (List.getD_append _ _ _ _ hlen).trans hw'
    · exact fun g hg => hm g (by simp [hg])

theorem eval_eq_of_masked {a b : ℕ} {v : Bool} {C : Circuit} {w w' : List Bool}
    (h : SameExcept a w w') (hb : b < w.length)
    (hw : w.getD b false = v) (hw' : w'.getD b false = v)
    (hm : ∀ g ∈ C.gates, Masked a b v g) (ho : C.output ≠ a) :
    C.eval w = C.eval w' := by
  exact (foldSame h hb hw hw' hm).2 _ ho


theorem foldInput {gs : List Gate} {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem eval_input {C : Circuit} {w : List Bool} (hi : C.output < w.length) :
    C.eval w = w.getD C.output false :=
  foldInput hi

end PEqualNP.Outside.L_meta_29834_aux

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_29834_aux

theorem PEqualNP.Outside.L_meta_29834 : (¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (i k : Fin C.gates.length), i.val = 4 ∧ PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 10 ∧ (∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = ((x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 6) || (x 6 && x 0))) ∧ 0 ∈ (C.gates.get i).inputs ∧ (∀ j : Fin C.gates.length, 0 ∈ (C.gates.get j).inputs → j = i) ∧ (C.gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ (C.gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ i.val < k.val ∧ 7 + i.val ∈ (C.gates.get k).inputs ∧ 5 ∈ (C.gates.get i).inputs ∧ 5 ≠ 0 ∧ 5 < 7 + i.val ∧ ∃ x : Fin 7 → Bool, x 0 = false ∧ x 1 = false ∧ x 6 = false ∧ (C.wires (List.ofFn x)).getD 5 false = true)) := by
  rintro ⟨C, i, k, hi, hfan, hsize, hval, hmem, hsingle, hop, hand, hik, huse, hb, hneq, hlt, hwit⟩
  have houtput : C.output ≠ 0 := by
    intro ho
    have he := hval (![true, false, false, false, false, false, false] : Fin 7 → Bool)
    change C.eval [true, false, false, false, false, false, false] = false at he
    have hread := eval_input (C := C) (w := [true, false, false, false, false, false, false]) (by simp [ho])
    rw [ho] at hread
    change C.eval [true, false, false, false, false, false, false] = true at hread
    rw [he] at hread
    contradiction
  have hm : ∀ g ∈ C.gates, Masked 0 5 true g := by
    intro g hg
    by_cases h : 0 ∈ g.inputs
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      have hj := hsingle j h
      subst j
      exact Or.inr ⟨hb, Or.inl ⟨hop, rfl⟩⟩
    · exact Or.inl h
  have hs : SameExcept 0 [false, true, false, false, false, true, false] [true, true, false, false, false, true, false] := by
    constructor
    · decide
    · intro j hj
      cases j with
      | zero => exact False.elim (hj rfl)
      | succ j => rfl
  have he := eval_eq_of_masked hs (by decide : 5 < ([false, true, false, false, false, true, false] : List Bool).length) (by decide) (by decide) hm houtput
  have hfalse := hval (![false, true, false, false, false, true, false] : Fin 7 → Bool)
  have htrue := hval (![true, true, false, false, false, true, false] : Fin 7 → Bool)
  change C.eval [false, true, false, false, false, true, false] = false at hfalse
  change C.eval [true, true, false, false, false, true, false] = true at htrue
  rw [hfalse, htrue] at he
  contradiction
