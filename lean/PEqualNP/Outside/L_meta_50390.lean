import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_50390

namespace LocalFreeComplement
open PEqualNP.CircuitLowerBounds

abbrev Signal (R : Type) := R → Bool

def zero {R : Type} : Signal R := fun _ => false


def combine {R : Type} (d : Fin 4) (a b : Signal R) : Signal R :=
  fun r => if d.val = 0 then a r && b r else
    if d.val = 1 then a r || b r else
    if d.val = 2 then a r && !b r else !a r && b r


def Legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def signal {R : Type} (w : List (Signal R)) (g : Gate) : Signal R :=
  fun r => g.op.eval (g.inputs.map fun i => (w.getD i zero) r)

def run {R : Type} (gs : List Gate) (w : List (Signal R)) : List (Signal R) :=
  gs.foldl (fun w g => w ++ [signal w g]) w


theorem read_map {R : Type} (r : R) (w : List (Signal R)) (i : Nat) :
    (w.map fun f => f r).getD i false = (w.getD i zero) r := by
  induction w generalizing i with
  | nil => rfl
  | cons f fs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem run_map {R : Type} (r : R) (gs : List Gate) (w : List (Signal R)) :
    (run gs w).map (fun f => f r) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f r) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [signal w g])).map (fun f => f r) = _
    rw [ih]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, signal]
    have he : (g.inputs.map fun i => (w.getD i zero) r) =
        (g.inputs.map fun i => (w.map fun f => f r).getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact (read_map r w i).symm
    rw [he]


def encode : (n : Nat) → Signal (Fin n) → BitVec n
  | 0, _ => 0
  | n+1, f => encode n (fun i => f i.succ) ++ BitVec.ofBool (f 0)

theorem encode_bit (n : Nat) (f : Signal (Fin n)) (i : Fin n) :
    (encode n f).getLsbD i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((encode n (fun i => f i.succ)) ++ BitVec.ofBool (f 0)).getLsbD 0 = f 0
      rw [BitVec.getLsbD_append]
      simp
    · change ((encode n (fun i => f i.succ)) ++ BitVec.ofBool (f 0)).getLsbD (j.val+1) = f j.succ
      rw [BitVec.getLsbD_append, ite_eq_right (by omega : ¬ j.val+1 < 1)]
      simpa only [Nat.add_sub_cancel] using ih (fun i => f i.succ) j

def wordCombine {n : Nat} (d : Fin 4) (a b : BitVec n) : BitVec n :=
  if d.val = 0 then a &&& b else if d.val = 1 then a ||| b else
    if d.val = 2 then a &&& ~~~b else ~~~a &&& b

theorem encode_combine {n : Nat} (d : Fin 4) (a b : Signal (Fin n)) :
    encode n (combine d a b) = wordCombine d (encode n a) (encode n b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have he := encode_bit n (combine d a b) ⟨i,hi⟩
  have ha := encode_bit n a ⟨i,hi⟩
  have hb := encode_bit n b ⟨i,hi⟩
  change (encode n (combine d a b)).getLsbD i = _
  rw [he]
  have ha' : (encode n a)[i] = a ⟨i,hi⟩ := by simpa [hi] using ha
  have hb' : (encode n b)[i] = b ⟨i,hi⟩ := by simpa [hi] using hb
  fin_cases d <;> simp [combine, wordCombine, hi, ha', hb']


end LocalFreeComplement


namespace LocalTripleBank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open LocalFreeComplement

abbrev Word := BitVec 6
abbrev Bank := List Word

def one : Word := 63

def init : Bank := [62,60,56,48,32,0,63]

def inputs : List (Signal (Fin 6)) :=
  [fun t => decide (0 < t.val), fun t => decide (1 < t.val),
    fun t => decide (2 < t.val), fun t => decide (3 < t.val),
    fun t => decide (4 < t.val), fun _ => false, fun _ => true]

theorem input_words : inputs.map (encode 6) = init := by decide
theorem input_rows (t : Fin 6) : inputs.map (fun f => f t) =
    (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true] := by
  fin_cases t <;> decide

theorem encode_false : encode 6 (fun _ : Fin 6 => false) = 0 := by decide
theorem encode_true : encode 6 (fun _ : Fin 6 => true) = one := by decide

theorem encode_and (a b : Signal (Fin 6)) :
    encode 6 (fun t => a t && b t) = encode 6 a &&& encode 6 b := by
  exact encode_combine (0 : Fin 4) a b

theorem encode_or (a b : Signal (Fin 6)) :
    encode 6 (fun t => a t || b t) = encode 6 a ||| encode 6 b := by
  exact encode_combine (1 : Fin 4) a b

theorem encode_not (a : Signal (Fin 6)) :
    encode 6 (fun t => !(a t)) = ~~~ (encode 6 a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [encode_bit 6 (fun t => !(a t)) ⟨i,hi⟩]
  have ha := encode_bit 6 a ⟨i,hi⟩
  have hh : (encode 6 a)[i] = a ⟨i,hi⟩ := by simpa [hi] using ha
  simp [hi,hh]

def Rel (w : List (Signal (Fin 6))) (bank : Bank) : Prop :=
  0 ∈ bank ∧ one ∈ bank ∧ ∀ f ∈ w, encode 6 f ∈ bank

theorem read_mem {w : List (Signal (Fin 6))} {bank : Bank}
    (h : Rel w bank) (i : Nat) : encode 6 (w.getD i zero) ∈ bank := by
  induction w generalizing i with
  | nil => change encode 6 (fun _ : Fin 6 => false) ∈ bank; rw [encode_false]; exact h.1
  | cons f fs ih =>
    cases i with
    | zero => exact h.2.2 f (by simp)
    | succ i => exact ih ⟨h.1,h.2.1,fun f hf => h.2.2 f (by simp [hf])⟩ i

def chargeNot (g : Gate) : Nat :=
  match g.op with
  | .not => 1
  | _ => 0

def notCost (gs : List Gate) : Nat := (gs.map chargeNot).sum

theorem notCost_eq (C : Circuit) : notCost C.gates = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount notCost
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨op,ins⟩
    cases op <;> simp [chargeNot,ih,Nat.add_comm]

theorem gate_options {w : List (Signal (Fin 6))} {bank : Bank}
    (h : Rel w bank) (g : Gate) (hg : Legal g) :
    let z := encode 6 (signal w g)
    z ∈ bank ∨
    (chargeNot g = 0 ∧ ∃ a ∈ bank, ∃ b ∈ bank, z = a &&& b ∨ z = a ||| b) ∨
    (chargeNot g = 1 ∧ ∃ a ∈ bank, z = ~~~a) := by
  rcases g with ⟨op,ins⟩
  rcases hg with ⟨ho,hl⟩
  change (op = .and ∨ op = .or ∨ op = .not) at ho
  change ins.length ≤ 2 at hl
  rcases ho with h₀ | h₀ | h₀
  · subst op
    rcases ins with _ | ⟨i,ins⟩
    · left
      change encode 6 (fun _ : Fin 6 => true) ∈ bank
      rw [encode_true]; exact h.2.1
    · rcases ins with _ | ⟨j,ins⟩
      · left
        have he : signal w ⟨.and,[i]⟩ = w.getD i zero := by funext t; simp [signal,GateOp.eval]
        rw [he]; exact read_mem h i
      · rcases ins with _ | ⟨k,ins⟩
        · right; left
          refine ⟨rfl,_,read_mem h i,_,read_mem h j,Or.inl ?_⟩
          have he : signal w ⟨.and,[i,j]⟩ = fun t => (w.getD i zero t) && (w.getD j zero t) := by funext t; simp [signal,GateOp.eval]
          rw [he,encode_and]
        · simp at hl
  · subst op
    rcases ins with _ | ⟨i,ins⟩
    · left; change encode 6 (fun _ : Fin 6 => false) ∈ bank
      rw [encode_false]; exact h.1
    · rcases ins with _ | ⟨j,ins⟩
      · left
        have he : signal w ⟨.or,[i]⟩ = w.getD i zero := by funext t; simp [signal,GateOp.eval]
        rw [he]; exact read_mem h i
      · rcases ins with _ | ⟨k,ins⟩
        · right; left
          refine ⟨rfl,_,read_mem h i,_,read_mem h j,Or.inr ?_⟩
          have he : signal w ⟨.or,[i,j]⟩ = fun t => (w.getD i zero t) || (w.getD j zero t) := by funext t; simp [signal,GateOp.eval]
          rw [he,encode_or]
        · simp at hl
  · subst op
    rcases ins with _ | ⟨i,ins⟩
    · left; change encode 6 (fun _ : Fin 6 => true) ∈ bank
      rw [encode_true]; exact h.2.1
    · right; right
      refine ⟨rfl,_,read_mem h i,?_⟩
      have he : signal w ⟨.not,i::ins⟩ = fun t => !(w.getD i zero t) := by funext t; simp [signal,GateOp.eval]
      rw [he,encode_not]

def binOptions (bank : Bank) : List Word :=
  (bank.flatMap fun a => bank.flatMap fun b => [a &&& b,a ||| b]).eraseDups

def notOptions (bank : Bank) : List Word := (bank.map fun a => ~~~a).eraseDups

inductive Can (target : List Word) : Nat → Nat → Bank → Prop
  | done {k n bank} : (∀ a ∈ target, a ∈ bank) → Can target k n bank
  | idle {k n bank} : Can target k n bank → Can target (k+1) n bank
  | idleNot {k n bank} : Can target k n bank → Can target (k+1) (n+1) bank
  | bin {k n bank z} : z ∈ binOptions bank → Can target k n (z::bank) →
      Can target (k+1) n bank
  | neg {k n bank z} : z ∈ notOptions bank → Can target k n (z::bank) →
      Can target (k+1) (n+1) bank

theorem rel_add {w : List (Signal (Fin 6))} {bank : Bank} (h : Rel w bank) (g : Gate) :
    Rel (w ++ [signal w g]) (encode 6 (signal w g) :: bank) := by
  refine ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2.1, ?_⟩
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact List.mem_cons_of_mem _ (h.2.2 f hf)
  · simp only [List.mem_singleton] at hf
    subst f; simp

theorem rel_skip {w : List (Signal (Fin 6))} {bank : Bank} (h : Rel w bank) (g : Gate)
    (hz : encode 6 (signal w g) ∈ bank) : Rel (w ++ [signal w g]) bank := by
  refine ⟨h.1,h.2.1,?_⟩
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h.2.2 f hf
  · simpa using (show f = signal w g from List.mem_singleton.mp hf) ▸ hz

theorem from_run {target : List Word} {gs : List Gate} {w : List (Signal (Fin 6))} {bank : Bank}
    (h : Rel w bank) (hg : ∀ g ∈ gs, Legal g)
    (ht : ∀ a ∈ target, ∃ f ∈ run gs w, encode 6 f = a) :
    Can target gs.length (notCost gs) bank := by
  induction gs generalizing w bank with
  | nil =>
    apply Can.done
    intro a ha
    obtain ⟨f,hf,he⟩ := ht a ha
    rw [←he]; exact h.2.2 f hf
  | cons g gs ih =>
    have hg0 := hg g (by simp)
    have hgs : ∀ g' ∈ gs, Legal g' := fun g' hm => hg g' (by simp [hm])
    have ht' : ∀ a ∈ target, ∃ f ∈ run gs (w ++ [signal w g]), encode 6 f = a := ht
    have hc : notCost (g::gs) = notCost gs + chargeNot g := by simp [notCost,Nat.add_comm]
    have hk : (g::gs).length = gs.length+1 := rfl
    rw [hc,hk]
    rcases gate_options h g hg0 with hz | ⟨hn,a,ha,b,hb,he⟩ | ⟨hn,a,ha,he⟩
    · have hr := ih (rel_skip h g hz) hgs ht'
      have hh : chargeNot g = 0 ∨ chargeNot g = 1 := by rcases g with ⟨op,ins⟩; cases op <;> simp [chargeNot]
      rcases hh with hh | hh
      · simpa [hh] using Can.idle hr
      · simpa [hh] using Can.idleNot hr
    · rw [hn,Nat.add_zero]
      apply Can.bin (z := encode 6 (signal w g))
      · unfold binOptions
        apply List.mem_eraseDups.mpr
        apply List.mem_flatMap.mpr
        refine ⟨a,ha,?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨b,hb,?_⟩
        simpa using he
      · exact ih (rel_add h g) hgs ht'
    · rw [hn]
      apply Can.neg (z := encode 6 (signal w g))
      · unfold notOptions
        exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,ha,he.symm⟩)
      · exact ih (rel_add h g) hgs ht'

theorem run_length (gs : List Gate) (w : List (Signal (Fin 6))) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [signal w g])).length = _
    rw [ih]
    simp; omega

theorem outputs_mem (C : Circuit) (p : Fin (7+C.size)) (a : Word)
    (ha : ∀ t : Fin 6,
      (C.wires ((List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true])).getD p.val false =
        a.getLsbD t.val) :
    ∃ f ∈ run C.gates inputs, encode 6 f = a := by
  let f := (run C.gates inputs).getD p.val zero
  refine ⟨f, ?_, ?_⟩
  · have hb : p.val < (run C.gates inputs).length := by rw [run_length]; exact p.isLt
    unfold f
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem ..
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let t : Fin 6 := ⟨i,hi⟩
    change (encode 6 f).getLsbD t.val = a.getLsbD t.val
    rw [encode_bit]
    change (run C.gates inputs).getD p.val zero t = _
    rw [← read_map t,run_map,input_rows]
    exact ha t

theorem circuit_can (C : Circuit) (a b c : Word) (p q r : Fin (7+C.size))
    (hlegal : FanInTwo C)
    (ha : ∀ t : Fin 6,
      let w := C.wires ((List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true])
      w.getD p.val false = a.getLsbD t.val ∧ w.getD q.val false = b.getLsbD t.val ∧
        w.getD r.val false = c.getLsbD t.val) :
    Can [a,b,c] C.size (PEqualNP.NotBracket.notCount C) init := by
  rw [←notCost_eq]
  apply from_run (w := inputs)
  · refine ⟨by decide, by decide, ?_⟩
    intro f hf
    rw [←input_words]
    exact List.mem_map.mpr ⟨f,hf,rfl⟩
  · intro g hg
    have hh := hlegal g hg
    simpa [Legal] using hh
  · intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl
    · exact outputs_mem C p _ (fun t => (ha t).1)
    · exact outputs_mem C q _ (fun t => (ha t).2.1)
    · exact outputs_mem C r _ (fun t => (ha t).2.2)


end LocalTripleBank


namespace LocalTripleBank

def missing (target bank : Bank) : Finset Word :=
  target.toFinset \ bank.toFinset

theorem missing_mono {target bank bank' : Bank}
    (h : ∀ w ∈ bank, w ∈ bank') : missing target bank' ⊆ missing target bank := by
  intro w hw
  simp only [missing, Finset.mem_sdiff, List.mem_toFinset] at hw ⊢
  exact ⟨hw.1, fun hb => hw.2 (h w hb)⟩

theorem missing_cons_le (target bank : Bank) (z : Word) :
    (missing target bank).card ≤ (missing target (z::bank)).card + 1 := by
  have h : missing target bank ⊆ insert z (missing target (z::bank)) := by
    intro w hw
    simp only [missing, Finset.mem_sdiff, List.mem_toFinset] at hw
    by_cases he : w=z
    · simp [he]
    · apply Finset.mem_insert_of_mem
      simp only [missing,Finset.mem_sdiff,List.mem_toFinset,List.mem_cons,not_or]
      exact ⟨hw.1,he,hw.2⟩
  calc
    _ ≤ (insert z (missing target (z::bank))).card := Finset.card_le_card h
    _ ≤ _ := Finset.card_insert_le _ _

theorem can_missing {target : Bank} {k n : Nat} {bank : Bank} (h : Can target k n bank) :
    (missing target bank).card ≤ k := by
  induction h with
  | @done k n bank hd =>
    have he : missing target bank = ∅ := by
      ext w
      simp only [missing, Finset.mem_sdiff, List.mem_toFinset, Finset.notMem_empty, iff_false]
      intro h
      exact h.2 (hd _ h.1)
    simp [he]
  | idle _ ih => omega
  | idleNot _ ih => omega
  | @bin k n bank z hz hc ih =>
    have hl:= missing_cons_le target bank z
    omega
  | @neg k n bank z hz hc ih =>
    have hl:= missing_cons_le target bank z
    omega

theorem binOptions_mono {bank bank' : Bank} {z : Word}
    (h : ∀ w ∈ bank, w ∈ bank') (hz : z ∈ binOptions bank) : z ∈ binOptions bank' := by
  simp only [binOptions, List.mem_eraseDups, List.mem_flatMap] at hz ⊢
  obtain ⟨a,ha,b,hb,hz⟩ := hz
  exact ⟨a,h _ ha,b,h _ hb,hz⟩

theorem notOptions_mono {bank bank' : Bank} {z : Word}
    (h : ∀ w ∈ bank, w ∈ bank') (hz : z ∈ notOptions bank) : z ∈ notOptions bank' := by
  simp only [notOptions,List.mem_eraseDups,List.mem_map] at hz ⊢
  obtain ⟨a,ha,hz⟩ := hz
  exact ⟨a,h _ ha,hz⟩

def search (target : Bank) : Nat → Nat → Bank → Bool
  | 0, _, bank => target.all (fun z => bank.contains z)
  | k+1,n,bank =>
    if (missing target bank).card > k+1 then false
    else target.all (fun z => bank.contains z) ||
      ((binOptions bank).filter (fun z => !bank.contains z)).any
        (fun z => search target k n (z::bank)) ||
      (match n with
      | 0 => false
      | n+1 => ((notOptions bank).filter (fun z => !bank.contains z)).any
          (fun z => search target k n (z::bank)))

theorem search_done {target bank : Bank} (h : ∀ w ∈ target, w ∈ bank) (cap nt : Nat) :
    search target cap nt bank = true := by
  have ht : target.all (fun z => bank.contains z) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    simpa using h z hz
  cases cap with
  | zero => exact ht
  | succ cap =>
    have he : missing target bank = ∅ := by
      ext w
      simp only [missing,Finset.mem_sdiff,List.mem_toFinset,Finset.notMem_empty,iff_false]
      intro hh
      exact hh.2 (h _ hh.1)
    have hp : ¬ (missing target bank).card > cap+1 := by rw [he]; simp
    simp only [search,if_neg hp,ht,Bool.true_or]

theorem coerce_cons_bank {bank bank' : Bank} {z : Word}
    (h : ∀ w ∈ bank, w ∈ bank') :
    ∀ w ∈ z::bank, w ∈ z::bank' := by
  intro w hw
  simp only [List.mem_cons] at hw ⊢
  exact hw.imp_right (h w)

theorem skip_cons_bank {bank bank' : Bank} {z : Word}
    (h : ∀ w ∈ bank, w ∈ bank') (hz : z∈bank') :
    ∀ w ∈ z::bank, w ∈ bank' := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hz
  · exact h _ hw

theorem search_sound {target bank : Bank} {k n : Nat} (h : Can target k n bank) :
    ∀ cap nt bank', k≤cap → n≤nt → (∀ w ∈ bank,w∈bank') →
      search target cap nt bank'=true := by
  induction h with
  | done hd =>
    intro cap nt bank' hk hn hb
    exact search_done (fun w hw => hb _ (hd _ hw)) cap nt
  | idle h ih =>
    intro cap nt bank' hk hn hb
    exact ih cap nt bank' (by omega) hn hb
  | idleNot h ih =>
    intro cap nt bank' hk hn hb
    exact ih cap nt bank' (by omega) (by omega) hb
  | @bin k n bank z hz hc ih =>
    intro cap nt bank' hk hn hb
    by_cases hm : z∈bank'
    · exact ih cap nt bank' (by omega) hn (skip_cons_bank hb hm)
    cases cap with
    | zero => omega
    | succ cap =>
      have hmiss := (Finset.card_le_card (missing_mono (target:=target) hb)).trans (can_missing (Can.bin hz hc))
      have hp : ¬ (missing target bank').card > cap+1 := by omega
      have hop : z ∈ (binOptions bank').filter (fun w => !bank'.contains w) := by
        exact List.mem_filter.mpr ⟨binOptions_mono hb hz,by simpa using hm⟩
      have hr := ih cap nt (z::bank') (by omega) hn (coerce_cons_bank hb)
      have ha : ((binOptions bank').filter (fun w => !bank'.contains w)).any
          (fun z=>search target cap nt (z::bank'))=true := List.any_eq_true.mpr ⟨z,hop,hr⟩
      simp only [search,if_neg hp,ha,Bool.or_true,Bool.true_or]
  | @neg k n bank z hz hc ih =>
    intro cap nt bank' hk hn hb
    by_cases hm : z∈bank'
    · exact ih cap nt bank' (by omega) (by omega) (skip_cons_bank hb hm)
    cases cap with
    | zero => omega
    | succ cap =>
      cases nt with
      | zero => omega
      | succ nt =>
        have hmiss := (Finset.card_le_card (missing_mono (target:=target) hb)).trans (can_missing (Can.neg hz hc))
        have hp : ¬ (missing target bank').card > cap+1 := by omega
        have hop : z ∈ (notOptions bank').filter (fun w => !bank'.contains w) := by
          exact List.mem_filter.mpr ⟨notOptions_mono hb hz,by simpa using hm⟩
        have hr := ih cap nt (z::bank') (by omega) (by omega) (coerce_cons_bank hb)
        have ha : ((notOptions bank').filter (fun w => !bank'.contains w)).any
            (fun z=>search target cap nt (z::bank'))=true := List.any_eq_true.mpr ⟨z,hop,hr⟩
        simp only [search,if_neg hp,ha,Bool.or_true,Bool.true_or]

theorem can_search {target bank : Bank} {k n : Nat} (h : Can target k n bank) :
    search target k n bank = true :=
  search_sound h k n bank le_rfl le_rfl (fun _ h => h)

end LocalTripleBank


namespace LocalTripleBank

def branchOptions (target bank : Bank) (cap : Nat) (ops : List Word) : List Word :=
  if (missing target bank).card=cap then
    target.eraseDups.filter (fun z => !bank.contains z && ops.contains z)
  else ops.filter (fun z => !bank.contains z)

theorem missing_cons_eq_of_not_target {target bank : Bank} {z : Word} (hz : z∉target) :
    missing target (z::bank)=missing target bank := by
  ext w
  simp only [missing,Finset.mem_sdiff,List.mem_toFinset,List.mem_cons,not_or]
  constructor
  · exact fun h=>⟨h.1,h.2.2⟩
  · intro h
    exact ⟨h.1,fun he=>hz (he ▸ h.1),h.2⟩

theorem branchOptions_mem {target bank ops : Bank} {cap : Nat} {z : Word}
    (ho : z∈ops) (hz : z∉bank)
    (hchild : (missing target (z::bank)).card < cap) :
    z∈branchOptions target bank cap ops := by
  unfold branchOptions
  by_cases he : (missing target bank).card=cap
  · rw [if_pos he]
    have ht : z∈target := by
      by_contra hnt
      rw [missing_cons_eq_of_not_target hnt,he] at hchild
      omega
    simp [ht,hz,ho]
  · rw [if_neg he]
    simp [ho,hz]

def searchTight (target : Bank) : Nat → Nat → Bank → Bool
  | 0, _, bank => target.all (fun z => bank.contains z)
  | k+1,n,bank =>
    if (missing target bank).card > k+1 then false
    else target.all (fun z => bank.contains z) ||
      (branchOptions target bank (k+1) (binOptions bank)).any
        (fun z => searchTight target k n (z::bank)) ||
      (match n with
      | 0 => false
      | n+1 => (branchOptions target bank (k+1) (notOptions bank)).any
          (fun z => searchTight target k n (z::bank)))

theorem searchTight_done {target bank : Bank} (h : ∀ w ∈ target, w ∈ bank) (cap nt : Nat) :
    searchTight target cap nt bank = true := by
  have ht : target.all (fun z => bank.contains z) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    simpa using h z hz
  cases cap with
  | zero => exact ht
  | succ cap =>
    have he : missing target bank = ∅ := by
      ext w
      simp only [missing,Finset.mem_sdiff,List.mem_toFinset,Finset.notMem_empty,iff_false]
      intro hh
      exact hh.2 (h _ hh.1)
    have hp : ¬ (missing target bank).card > cap+1 := by rw [he]; simp
    simp only [searchTight,if_neg hp,ht,Bool.true_or]


theorem searchTight_sound {target bank : Bank} {k n : Nat} (h : Can target k n bank) :
    ∀ cap nt bank', k≤cap → n≤nt → (∀ w ∈ bank,w∈bank') →
      searchTight target cap nt bank'=true := by
  induction h with
  | done hd =>
    intro cap nt bank' hk hn hb
    exact searchTight_done (fun w hw => hb _ (hd _ hw)) cap nt
  | idle h ih =>
    intro cap nt bank' hk hn hb
    exact ih cap nt bank' (by omega) hn hb
  | idleNot h ih =>
    intro cap nt bank' hk hn hb
    exact ih cap nt bank' (by omega) (by omega) hb
  | @bin k n bank z hz hc ih =>
    intro cap nt bank' hk hn hb
    by_cases hm : z∈bank'
    · exact ih cap nt bank' (by omega) hn (skip_cons_bank hb hm)
    cases cap with
    | zero => omega
    | succ cap =>
      have hmiss := (Finset.card_le_card (missing_mono (target:=target) hb)).trans (can_missing (Can.bin hz hc))
      have hp : ¬ (missing target bank').card > cap+1 := by omega
      have hop : z ∈ branchOptions target bank' (cap+1) (binOptions bank') := by
        have hchild := (Finset.card_le_card (missing_mono (target:=target) (coerce_cons_bank (z:=z) hb))).trans (can_missing hc)
        exact branchOptions_mem (binOptions_mono hb hz) hm (by omega)
      have hr := ih cap nt (z::bank') (by omega) hn (coerce_cons_bank hb)
      have ha : (branchOptions target bank' (cap+1) (binOptions bank')).any
          (fun z=>searchTight target cap nt (z::bank'))=true := List.any_eq_true.mpr ⟨z,hop,hr⟩
      simp only [searchTight,if_neg hp,ha,Bool.or_true,Bool.true_or]
  | @neg k n bank z hz hc ih =>
    intro cap nt bank' hk hn hb
    by_cases hm : z∈bank'
    · exact ih cap nt bank' (by omega) (by omega) (skip_cons_bank hb hm)
    cases cap with
    | zero => omega
    | succ cap =>
      cases nt with
      | zero => omega
      | succ nt =>
        have hmiss := (Finset.card_le_card (missing_mono (target:=target) hb)).trans (can_missing (Can.neg hz hc))
        have hp : ¬ (missing target bank').card > cap+1 := by omega
        have hop : z ∈ branchOptions target bank' (cap+1) (notOptions bank') := by
          have hchild := (Finset.card_le_card (missing_mono (target:=target) (coerce_cons_bank (z:=z) hb))).trans (can_missing hc)
          exact branchOptions_mem (notOptions_mono hb hz) hm (by omega)
        have hr := ih cap nt (z::bank') (by omega) (by omega) (coerce_cons_bank hb)
        have ha : (branchOptions target bank' (cap+1) (notOptions bank')).any
            (fun z=>searchTight target cap nt (z::bank'))=true := List.any_eq_true.mpr ⟨z,hop,hr⟩
        simp only [searchTight,if_neg hp,ha,Bool.or_true,Bool.true_or]

theorem can_searchTight {target bank : Bank} {k n : Nat} (h : Can target k n bank) :
    searchTight target k n bank = true :=
  searchTight_sound h k n bank le_rfl le_rfl (fun _ h => h)

end LocalTripleBank


namespace LocalTripleBank

def missingCount (target bank : Bank) : Nat :=
  (target.filter (fun z=>!bank.contains z)).length

theorem missingCount_eq {target bank : Bank} (hn : target.Nodup) :
    missingCount target bank = (missing target bank).card := by
  have he : (target.filter (fun z=>!bank.contains z)).toFinset = missing target bank := by
    ext z
    simp [missing]
  unfold missingCount
  rw [←he,List.toFinset_card_of_nodup (List.Nodup.filter _ hn)]

def directBin (bank : Bank) (z : Word) : Bool :=
  bank.any (fun a => bank.any (fun b => (a &&& b == z) || (a ||| b == z)))

def directNeg (bank : Bank) (z : Word) : Bool :=
  bank.any (fun a => (~~~a == z))

theorem directBin_of_mem {bank : Bank} {z : Word} (hz : z∈binOptions bank) : directBin bank z=true := by
  simp only [binOptions,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,List.mem_singleton] at hz
  obtain ⟨a,ha,b,hb,h⟩ := hz
  apply List.any_eq_true.mpr
  refine ⟨a,ha,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨b,hb,?_⟩
  simp at h
  rcases h with h|h
  · simp [h]
  · simp [h]

theorem directNeg_of_mem {bank : Bank} {z : Word} (hz : z∈notOptions bank) : directNeg bank z=true := by
  simp only [notOptions,List.mem_eraseDups,List.mem_map] at hz
  obtain ⟨a,ha,h⟩ := hz
  exact List.any_eq_true.mpr ⟨a,ha,by simp [h]⟩

def binBranchFast (target bank : Bank) (cap : Nat) : List Word :=
  if missingCount target bank=cap then
    target.eraseDups.filter (fun z => !bank.contains z && directBin bank z)
  else (binOptions bank).filter (fun z => !bank.contains z)

def negBranchFast (target bank : Bank) (cap : Nat) : List Word :=
  if missingCount target bank=cap then
    target.eraseDups.filter (fun z => !bank.contains z && directNeg bank z)
  else (notOptions bank).filter (fun z => !bank.contains z)

theorem binBranchFast_mem {target bank : Bank} {cap : Nat} {z : Word}
    (hnt : target.Nodup) (ho : z∈binOptions bank) (hz : z∉bank)
    (hchild : (missing target (z::bank)).card < cap) :
    z∈binBranchFast target bank cap := by
  unfold binBranchFast
  by_cases he : missingCount target bank=cap
  · rw [if_pos he]
    have ht : z∈target := by
      by_contra hnt2
      rw [missingCount_eq hnt] at he
      rw [missing_cons_eq_of_not_target hnt2,he] at hchild
      omega
    simp [ht,hz,directBin_of_mem ho]
  · rw [if_neg he]
    simp [ho,hz]

theorem negBranchFast_mem {target bank : Bank} {cap : Nat} {z : Word}
    (hnt : target.Nodup) (ho : z∈notOptions bank) (hz : z∉bank)
    (hchild : (missing target (z::bank)).card < cap) :
    z∈negBranchFast target bank cap := by
  unfold negBranchFast
  by_cases he : missingCount target bank=cap
  · rw [if_pos he]
    have ht : z∈target := by
      by_contra hnt2
      rw [missingCount_eq hnt] at he
      rw [missing_cons_eq_of_not_target hnt2,he] at hchild
      omega
    simp [ht,hz,directNeg_of_mem ho]
  · rw [if_neg he]
    simp [ho,hz]

def searchFast (target : Bank) : Nat → Nat → Bank → Bool
  | 0, _, bank => target.all (fun z => bank.contains z)
  | k+1,n,bank =>
    if missingCount target bank > k+1 then false
    else target.all (fun z => bank.contains z) ||
      (binBranchFast target bank (k+1)).any
        (fun z => searchFast target k n (z::bank)) ||
      (match n with
      | 0 => false
      | n+1 => (negBranchFast target bank (k+1)).any
          (fun z => searchFast target k n (z::bank)))

theorem searchFast_done {target bank : Bank} (hnt : target.Nodup) (h : ∀ w ∈ target, w ∈ bank) (cap nt : Nat) :
    searchFast target cap nt bank = true := by
  have ht : target.all (fun z => bank.contains z) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    simpa using h z hz
  cases cap with
  | zero => exact ht
  | succ cap =>
    have he : missing target bank = ∅ := by
      ext w
      simp only [missing,Finset.mem_sdiff,List.mem_toFinset,Finset.notMem_empty,iff_false]
      intro hh
      exact hh.2 (h _ hh.1)
    have hp : ¬ missingCount target bank > cap+1 := by rw [missingCount_eq hnt,he]; simp
    simp only [searchFast,if_neg hp,ht,Bool.true_or]


theorem searchFast_sound {target bank : Bank} {k n : Nat} (hnt : target.Nodup) (h : Can target k n bank) :
    ∀ cap nt bank', k≤cap → n≤nt → (∀ w ∈ bank,w∈bank') →
      searchFast target cap nt bank'=true := by
  induction h with
  | done hd =>
    intro cap nt bank' hk hn hb
    exact searchFast_done hnt (fun w hw => hb _ (hd _ hw)) cap nt
  | idle h ih =>
    intro cap nt bank' hk hn hb
    exact ih cap nt bank' (by omega) hn hb
  | idleNot h ih =>
    intro cap nt bank' hk hn hb
    exact ih cap nt bank' (by omega) (by omega) hb
  | @bin k n bank z hz hc ih =>
    intro cap nt bank' hk hn hb
    by_cases hm : z∈bank'
    · exact ih cap nt bank' (by omega) hn (skip_cons_bank hb hm)
    cases cap with
    | zero => omega
    | succ cap =>
      have hmiss := (Finset.card_le_card (missing_mono (target:=target) hb)).trans (can_missing (Can.bin hz hc))
      have hp : ¬ missingCount target bank' > cap+1 := by rw [missingCount_eq hnt]; omega
      have hop : z ∈ binBranchFast target bank' (cap+1) := by
        have hchild := (Finset.card_le_card (missing_mono (target:=target) (coerce_cons_bank (z:=z) hb))).trans (can_missing hc)
        exact binBranchFast_mem hnt (binOptions_mono hb hz) hm (by omega)
      have hr := ih cap nt (z::bank') (by omega) hn (coerce_cons_bank hb)
      have ha : (binBranchFast target bank' (cap+1)).any
          (fun z=>searchFast target cap nt (z::bank'))=true := List.any_eq_true.mpr ⟨z,hop,hr⟩
      simp only [searchFast,if_neg hp,ha,Bool.or_true,Bool.true_or]
  | @neg k n bank z hz hc ih =>
    intro cap nt bank' hk hn hb
    by_cases hm : z∈bank'
    · exact ih cap nt bank' (by omega) (by omega) (skip_cons_bank hb hm)
    cases cap with
    | zero => omega
    | succ cap =>
      cases nt with
      | zero => omega
      | succ nt =>
        have hmiss := (Finset.card_le_card (missing_mono (target:=target) hb)).trans (can_missing (Can.neg hz hc))
        have hp : ¬ missingCount target bank' > cap+1 := by rw [missingCount_eq hnt]; omega
        have hop : z ∈ negBranchFast target bank' (cap+1) := by
          have hchild := (Finset.card_le_card (missing_mono (target:=target) (coerce_cons_bank (z:=z) hb))).trans (can_missing hc)
          exact negBranchFast_mem hnt (notOptions_mono hb hz) hm (by omega)
        have hr := ih cap nt (z::bank') (by omega) (by omega) (coerce_cons_bank hb)
        have ha : (negBranchFast target bank' (cap+1)).any
            (fun z=>searchFast target cap nt (z::bank'))=true := List.any_eq_true.mpr ⟨z,hop,hr⟩
        simp only [searchFast,if_neg hp,ha,Bool.or_true,Bool.true_or]

theorem can_searchFast {target bank : Bank} {k n : Nat} (hnt : target.Nodup) (h : Can target k n bank) :
    searchFast target k n bank = true :=
  searchFast_sound hnt h k n bank le_rfl le_rfl (fun _ h => h)

end LocalTripleBank

namespace LocalTripleBank
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split2 : searchFast [18,24,28] 4 1 (61::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split3 : searchFast [18,24,28] 4 1 (57::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split4 : searchFast [18,24,28] 4 1 (49::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split5 : searchFast [18,24,28] 4 1 (33::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split6 : searchFast [18,24,28] 4 0 (3::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split7 : searchFast [18,24,28] 4 0 (7::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split8 : searchFast [18,24,28] 4 0 (15::1::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split9 : searchFast [18,24,28] 4 0 (31::1::init)=false := by decide +kernel
theorem split1 : searchFast [18,24,28] 5 1 (1::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (1::init) > 5 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((1::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (1::init) 5=[61,57,49,33] := by decide +kernel
  have hn : negBranchFast [18,24,28] (1::init) 5=[3,7,15,31] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split2,split3,split4,split5,split6,split7,split8,split9]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split11 : searchFast [18,24,28] 4 1 (2::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split12 : searchFast [18,24,28] 4 1 (59::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split13 : searchFast [18,24,28] 4 1 (51::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split14 : searchFast [18,24,28] 4 1 (35::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split15 : searchFast [18,24,28] 4 0 (1::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split16 : searchFast [18,24,28] 4 0 (7::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split17 : searchFast [18,24,28] 4 0 (15::3::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split18 : searchFast [18,24,28] 4 0 (31::3::init)=false := by decide +kernel
theorem split10 : searchFast [18,24,28] 5 1 (3::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (3::init) > 5 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((3::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (3::init) 5=[2,59,51,35] := by decide +kernel
  have hn : negBranchFast [18,24,28] (3::init) 5=[1,7,15,31] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split11,split12,split13,split14,split15,split16,split17,split18]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split20 : searchFast [18,24,28] 4 1 (6::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split21 : searchFast [18,24,28] 4 1 (4::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split22 : searchFast [18,24,28] 4 1 (55::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split23 : searchFast [18,24,28] 4 1 (39::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split24 : searchFast [18,24,28] 4 0 (1::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split25 : searchFast [18,24,28] 4 0 (3::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split26 : searchFast [18,24,28] 4 0 (15::7::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split27 : searchFast [18,24,28] 4 0 (31::7::init)=false := by decide +kernel
theorem split19 : searchFast [18,24,28] 5 1 (7::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (7::init) > 5 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((7::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (7::init) 5=[6,4,55,39] := by decide +kernel
  have hn : negBranchFast [18,24,28] (7::init) 5=[1,3,15,31] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split20,split21,split22,split23,split24,split25,split26,split27]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split29 : searchFast [18,24,28] 4 1 (14::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split30 : searchFast [18,24,28] 4 1 (12::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split31 : searchFast [18,24,28] 4 1 (8::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split32 : searchFast [18,24,28] 4 1 (47::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split33 : searchFast [18,24,28] 4 0 (1::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split34 : searchFast [18,24,28] 4 0 (3::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split35 : searchFast [18,24,28] 4 0 (7::15::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split36 : searchFast [18,24,28] 4 0 (31::15::init)=false := by decide +kernel
theorem split28 : searchFast [18,24,28] 5 1 (15::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (15::init) > 5 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((15::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (15::init) 5=[14,12,8,47] := by decide +kernel
  have hn : negBranchFast [18,24,28] (15::init) 5=[1,3,7,31] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split29,split30,split31,split32,split33,split34,split35,split36]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split38 : searchFast [18,24,28] 4 1 (30::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split41 : searchFast [18,24,28] 2 1 (16::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split42 : searchFast [18,24,28] 2 1 (30::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split43 : searchFast [18,24,28] 2 0 (39::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split44 : searchFast [18,24,28] 2 0 (35::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split45 : searchFast [18,24,28] 2 0 (1::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split46 : searchFast [18,24,28] 2 0 (3::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split47 : searchFast [18,24,28] 2 0 (7::24::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split48 : searchFast [18,24,28] 2 0 (15::24::28::31::init)=false := by decide +kernel
theorem split40 : searchFast [18,24,28] 3 1 (24::28::31::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (24::28::31::init) > 3 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((24::28::31::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (24::28::31::init) 3=[16,30] := by decide +kernel
  have hn : negBranchFast [18,24,28] (24::28::31::init) 3=[39,35,1,3,7,15] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split41,split42,split43,split44,split45,split46,split47,split48]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split49 : searchFast [18,24,28] 3 1 (16::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split50 : searchFast [18,24,28] 3 1 (30::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split51 : searchFast [18,24,28] 3 0 (35::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split52 : searchFast [18,24,28] 3 0 (1::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split53 : searchFast [18,24,28] 3 0 (3::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split54 : searchFast [18,24,28] 3 0 (7::28::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split55 : searchFast [18,24,28] 3 0 (15::28::31::init)=false := by decide +kernel
theorem split39 : searchFast [18,24,28] 4 1 (28::31::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (28::31::init) > 4 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((28::31::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (28::31::init) 4=[24,16,30] := by decide +kernel
  have hn : negBranchFast [18,24,28] (28::31::init) 4=[35,1,3,7,15] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split40,split49,split50,split51,split52,split53,split54,split55]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split57 : searchFast [18,24,28] 3 1 (16::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split58 : searchFast [18,24,28] 3 1 (30::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split60 : searchFast [18,24,28] 2 1 (16::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split61 : searchFast [18,24,28] 2 1 (30::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split62 : searchFast [18,24,28] 2 0 (35::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split63 : searchFast [18,24,28] 2 0 (39::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split64 : searchFast [18,24,28] 2 0 (1::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split65 : searchFast [18,24,28] 2 0 (3::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split66 : searchFast [18,24,28] 2 0 (7::28::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split67 : searchFast [18,24,28] 2 0 (15::28::24::31::init)=false := by decide +kernel
theorem split59 : searchFast [18,24,28] 3 1 (28::24::31::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (28::24::31::init) > 3 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((28::24::31::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (28::24::31::init) 3=[16,30] := by decide +kernel
  have hn : negBranchFast [18,24,28] (28::24::31::init) 3=[35,39,1,3,7,15] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split60,split61,split62,split63,split64,split65,split66,split67]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split68 : searchFast [18,24,28] 3 0 (39::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split69 : searchFast [18,24,28] 3 0 (1::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split70 : searchFast [18,24,28] 3 0 (3::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split71 : searchFast [18,24,28] 3 0 (7::24::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split72 : searchFast [18,24,28] 3 0 (15::24::31::init)=false := by decide +kernel
theorem split56 : searchFast [18,24,28] 4 1 (24::31::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (24::31::init) > 4 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((24::31::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (24::31::init) 4=[16,30,28] := by decide +kernel
  have hn : negBranchFast [18,24,28] (24::31::init) 4=[39,1,3,7,15] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split57,split58,split59,split68,split69,split70,split71,split72]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split73 : searchFast [18,24,28] 4 1 (16::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split74 : searchFast [18,24,28] 4 0 (1::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split75 : searchFast [18,24,28] 4 0 (3::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split76 : searchFast [18,24,28] 4 0 (7::31::init)=false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem split77 : searchFast [18,24,28] 4 0 (15::31::init)=false := by decide +kernel
theorem split37 : searchFast [18,24,28] 5 1 (31::init)=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) (31::init) > 5 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => ((31::init)).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] (31::init) 5=[30,28,24,16] := by decide +kernel
  have hn : negBranchFast [18,24,28] (31::init) 5=[1,3,7,15] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split38,split39,split56,split73,split74,split75,split76,split77]
theorem root_split : searchFast [18,24,28] 6 2 init=false := by
  have hmiss : ¬ missingCount ([18,24,28] : Bank) init > 6 := by decide +kernel
  have hall : ([18,24,28] : Bank).all (fun z => (init).contains z)=false := by decide +kernel
  have hb : binBranchFast [18,24,28] init 6=[] := by decide +kernel
  have hn : negBranchFast [18,24,28] init 6=[1,3,7,15,31] := by decide +kernel
  rw [searchFast]
  simp only [if_neg hmiss,hall,hb,hn,List.any_nil,List.any_cons,Bool.false_or,split1,split10,split19,split28,split37]
end LocalTripleBank
end PEqualNP.Outside.L_meta_50390

theorem PEqualNP.Outside.L_meta_50390 : (¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 6 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (18 : Nat).testBit t.val ∧
    w.getD q.val false = (24 : Nat).testBit t.val ∧
    w.getD r.val false = (28 : Nat).testBit t.val)) := by
  rintro ⟨D,p,q,r,hlegal,hread,hn,hk,hw⟩
  have hc := PEqualNP.Outside.L_meta_50390.LocalTripleBank.circuit_can D 18 24 28 p q r hlegal hw
  have hs := PEqualNP.Outside.L_meta_50390.LocalTripleBank.searchFast_sound (by decide) hc 6 2 PEqualNP.Outside.L_meta_50390.LocalTripleBank.init hk hn (fun _ h => h)
  rw [PEqualNP.Outside.L_meta_50390.LocalTripleBank.root_split] at hs
  contradiction
