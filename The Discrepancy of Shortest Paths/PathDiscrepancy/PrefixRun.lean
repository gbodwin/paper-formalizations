import PathDiscrepancy.Budget

/-! §5.3.1. Explicit scan in input order with finite fuel. Count row
inspections, including the last unsuccessful scan. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

def block (Y : Finset V) (k : ℕ) (p : List V) := (retain Y p).take k

inductive Extraction (P : Finset (List V)) (k : ℕ) :
    Finset V → Finset (List V) → Prop
  | stop {Y : Finset V} (done : ∀ p ∈ P, (retain Y p).length < k) : Extraction P k Y ∅
  | step {Y : Finset V} {C : Finset (List V)} {p : List V} (hp : p ∈ P) (sz : k ≤ (retain Y p).length)
      (rest : Extraction P k (Y \ (block Y k p).toFinset) C) :
      Extraction P k Y (insert (block Y k p) C)

def search (Y : Finset V) (k : ℕ) : List (List V) → Option (List V) × ℕ
  | [] => (none,0)
  | p::ps =>
    if k ≤ (retain Y p).length then (some p,1)
    else let t := search Y k ps; (t.1,t.2+1)

theorem search_spec (Y : Finset V) (k : ℕ) (ps : List (List V)) :
    (search Y k ps).2 ≤ ps.length ∧
    (∀ p, (search Y k ps).1 = some p → p ∈ ps ∧ k ≤ (retain Y p).length) ∧
    ((search Y k ps).1 = none → ∀ p ∈ ps, (retain Y p).length < k) := by
  induction ps with
  | nil => simp [search]
  | cons x xs ih =>
    obtain ⟨count,hit,miss⟩ := ih
    rw [search]
    split
    · rename_i h
      simp [h]
    · rename_i h
      exact ⟨Nat.succ_le_succ count,
        fun p hp => ⟨List.mem_cons_of_mem _ (hit p hp).1,(hit p hp).2⟩,
        fun eq p hp => (List.mem_cons.mp hp).elim
          (fun e => e.symm ▸ Nat.lt_of_not_le h) (miss eq p)⟩

def scan (ps : List (List V)) (k : ℕ) : ℕ → Finset V → Finset (List V) × ℕ
  | 0,_ => (∅,0)
  | fuel+1,Y =>
    let t := search Y k ps
    match t.1 with
    | none => (∅,t.2)
    | some p =>
      let b := block Y k p
      let r := scan ps k fuel (Y \ b.toFinset)
      (insert b r.1,t.2 + r.2)

theorem block_strict (pos : 0 < k) {p : List V} (sz : k ≤ (retain Y p).length) :
    Y \ (block Y k p).toFinset ⊂ Y := by
  have len : 0 < (block Y k p).length := by rw [block,List.length_take,min_eq_left sz]; exact pos
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos len)
  have vy : v ∈ Y := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hv)).2
  exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h vy)).2 (List.mem_toFinset.mpr hv)⟩

theorem scan_spec (ps : List (List V)) (pos : 0 < k) (fuel : ℕ) (room : Y.card < fuel) :
    Extraction ps.toFinset k Y (scan ps k fuel Y).1 ∧
    (scan ps k fuel Y).2 ≤ fuel * ps.length := by
  induction fuel generalizing Y with
  | zero => omega
  | succ n ih =>
    obtain ⟨count,hit,miss⟩ := search_spec Y k ps
    rw [scan,Nat.succ_mul]
    dsimp only
    cases eq : (search Y k ps).1 with
    | none =>
      exact ⟨.stop (fun p hp => miss eq p (List.mem_toFinset.mp hp)),
        count.trans (Nat.le_add_left _ _)⟩
    | some p =>
      obtain ⟨hp,sz⟩ := hit p eq
      have strict := card_lt_card (block_strict pos sz)
      obtain ⟨rs,bound⟩ := ih (Y := Y \ (block Y k p).toFinset) (by omega)
      exact ⟨.step (List.mem_toFinset.mpr hp) sz rs,
        (Nat.add_le_add count bound).trans_eq (Nat.add_comm _ _)⟩

end PathDiscrepancy
