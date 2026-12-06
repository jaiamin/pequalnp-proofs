import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171474
open PEqualNP.MetaComplexity

private abbrev Assignment (n : ℕ) := Fin n → Bool

private abbrev TruthTable (n : ℕ) := Assignment n → Bool

private def restrict {n : ℕ} (φ : DMFormula n) (Y : Finset (Fin n))
    (a : Assignment n) : TruthTable n :=
  fun y => φ.eval (fun i => if i ∈ Y then y i else a i)

private def restrictions {n : ℕ} (φ : DMFormula n) (Y : Finset (Fin n)) :
    Finset (TruthTable n) :=
  Finset.univ.image (restrict φ Y)

private abbrev varies {n : ℕ} (g : TruthTable n) : Prop :=
  ∃ y y' : Assignment n, g y ≠ g y'

private def varying {n : ℕ} (R : Finset (TruthTable n)) : Finset (TruthTable n) :=
  R.filter (fun g => ∃ y y' : Assignment n, g y ≠ g y')

private def constantTable {n : ℕ} (b : Bool) : TruthTable n := fun _ => b

private theorem constant_of_not_varies {n : ℕ} {g : TruthTable n} (hg : ¬ varies g) :
    g = constantTable (g (fun _ => false)) := by
  funext y
  exact not_not.mp (fun h => hg ⟨y, fun _ => false, h⟩)

private theorem varying_membership {n : ℕ} {R : Finset (TruthTable n)} {g : TruthTable n} :
    g ∈ varying R ↔ g ∈ R ∧ varies g := by
  simp only [varying, Finset.mem_filter]

private theorem constant_not_mem_varying {n : ℕ} (R : Finset (TruthTable n)) (b : Bool) :
    constantTable b ∉ varying R := by
  rintro h
  obtain ⟨y, y', hne⟩ := (varying_membership.mp h).2
  exact hne rfl

private theorem mem_varying_or_neutral {n : ℕ} (e : Bool) {R : Finset (TruthTable n)}
    {f : TruthTable n} (hf : f ∈ R) (hne : f ≠ constantTable (!e)) :
    f ∈ insert (constantTable e) (varying R) := by
  by_cases hv : varies f
  · exact Finset.mem_insert_of_mem (varying_membership.mpr ⟨hf, hv⟩)
  · apply Finset.mem_insert.mpr
    left
    have heq := constant_of_not_varies hv
    have hbit : f (fun _ => false) ≠ !e :=
      fun h => hne (heq.trans (congrArg constantTable h))
    have hbool : ∀ a b : Bool, a ≠ !b → a = b := by decide
    exact heq.trans (congrArg constantTable (hbool _ _ hbit))

private def combine {n : ℕ} (e : Bool) (f g : TruthTable n) : TruthTable n :=
  fun y => if e then f y && g y else f y || g y

private theorem branch_bound {n : ℕ} (e : Bool) (R S T : Finset (TruthTable n))
    (cover : ∀ g ∈ T, ∃ f ∈ R, ∃ h ∈ S, combine e f h = g) :
    (varying T).card + 1 ≤ ((varying R).card + 1) * ((varying S).card + 1) := by
  let A := insert (constantTable e) (varying R)
  let B := insert (constantTable e) (varying S)
  have hsub :
      insert (constantTable e) (varying T) ⊆
        (A ×ˢ B).image (fun p => combine e p.1 p.2) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · refine Finset.mem_image.mpr ⟨(constantTable e, constantTable e), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · funext y
        cases e <;> rfl
    · obtain ⟨hg, hv⟩ := varying_membership.mp hg
      obtain ⟨f, hf, h, hh, rfl⟩ := cover g hg
      obtain ⟨y, y', hne⟩ := hv
      have hfa : f ≠ constantTable (!e) := by
        intro hf'
        apply hne
        rw [hf']
        cases e <;> simp [combine, constantTable]
      have hha : h ≠ constantTable (!e) := by
        intro hh'
        apply hne
        rw [hh']
        cases e <;> simp [combine, constantTable]
      exact Finset.mem_image.mpr
        ⟨(f, h), Finset.mem_product.mpr
          ⟨mem_varying_or_neutral e hf hfa, mem_varying_or_neutral e hh hha⟩, rfl⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_insert_of_notMem (constant_not_mem_varying T e), Finset.card_product] at hc
  exact hc.trans (Nat.mul_le_mul (Finset.card_insert_le _ _) (Finset.card_insert_le _ _))

private theorem branch_restrictions {n : ℕ} (Y : Finset (Fin n)) (e : Bool)
    (φ ψ θ : DMFormula n)
    (hθ : ∀ a : Assignment n, θ.eval a = combine e φ.eval ψ.eval a) :
    (varying (restrictions θ Y)).card + 1 ≤
      ((varying (restrictions φ Y)).card + 1) * ((varying (restrictions ψ Y)).card + 1) := by
  apply branch_bound e
  intro g hg
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨restrict φ Y a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
    restrict ψ Y a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
    funext (fun _ => (hθ _).symm)⟩

private noncomputable def leavesIn {n : ℕ} (Y : Finset (Fin n)) (φ : DMFormula n) : ℕ :=
  DMFormula.rec (motive := fun _ => ℕ) (fun i _ => if i ∈ Y then 1 else 0)
    (fun _ _ => Nat.add) (fun _ _ => Nat.add) φ

private theorem count_varying {n : ℕ} (Y : Finset (Fin n)) (φ : DMFormula n) :
    (varying (restrictions φ Y)).card + 1 ≤ 2 ^ leavesIn Y φ := by
  induction φ with
  | lit i b =>
      by_cases hi : i ∈ Y
      · have hsub : varying (restrictions (.lit i b) Y) ⊆
            ({fun y => if b then y i else !y i} : Finset (TruthTable n)) := by
          intro g hg
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (varying_membership.mp hg).1
          apply Finset.mem_singleton.mpr
          funext y
          simp [restrict, DMFormula.eval, hi]
        have h := Finset.card_le_card hsub
        simpa [leavesIn, hi] using Nat.add_le_add_right h 1
      · have he : varying (restrictions (.lit i b) Y) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro g hg
          obtain ⟨hg, y, y', hne⟩ := varying_membership.mp hg
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
          exact hne (by simp [restrict, DMFormula.eval, hi])
        simp [he, leavesIn, hi]
  | and φ ψ hφ hψ =>
      change _ ≤ 2 ^ (leavesIn Y φ + leavesIn Y ψ)
      rw [pow_add]
      exact (branch_restrictions Y true φ ψ (.and φ ψ) (fun _ => rfl)).trans
        (Nat.mul_le_mul hφ hψ)
  | or φ ψ hφ hψ =>
      change _ ≤ 2 ^ (leavesIn Y φ + leavesIn Y ψ)
      rw [pow_add]
      exact (branch_restrictions Y false φ ψ (.or φ ψ) (fun _ => rfl)).trans
        (Nat.mul_le_mul hφ hψ)

private theorem count_all {n : ℕ} (R : Finset (TruthTable n)) :
    R.card ≤ (varying R).card + 2 := by
  let C : Finset (TruthTable n) := {constantTable false, constantTable true}
  have hsub : R ⊆ varying R ∪ C := by
    intro f hf
    apply Finset.mem_union.mpr
    by_cases hv : varies f
    · exact Or.inl (varying_membership.mpr ⟨hf, hv⟩)
    · right
      have heq := constant_of_not_varies hv
      cases hb : f (fun _ => false) <;> simp [C, hb] at heq ⊢ <;> simp [heq]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _))

end PEqualNP.Outside.L_meta_171474

theorem PEqualNP.Outside.L_meta_171474 :
    ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (Y : Finset (Fin n)),
      let t := PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => ℕ) (fun i _ => if i ∈ Y then 1 else 0) (fun _ _ => Nat.add) (fun _ _ => Nat.add) φ
      let R := Finset.univ.image (fun a : Fin n → Bool => fun y : Fin n → Bool => φ.eval (fun i : Fin n => if i ∈ Y then y i else a i))
      R.card ≤ 2 ^ t + 1 ∧ (R.filter (fun g => ∃ y y' : Fin n → Bool, g y ≠ g y')).card + 1 ≤ 2 ^ t := by
  intro n φ Y
  open PEqualNP.Outside.L_meta_171474 in
  change (restrictions φ Y).card ≤ 2 ^ leavesIn Y φ + 1 ∧
    (varying (restrictions φ Y)).card + 1 ≤ 2 ^ leavesIn Y φ
  open PEqualNP.Outside.L_meta_171474 in
  have hv := count_varying Y φ
  open PEqualNP.Outside.L_meta_171474 in
  have hc := count_all (restrictions φ Y)
  exact ⟨by omega, hv⟩
