import Spanning.MatchRows

namespace Spanning.Lower

/-- One matching cell per call. A reply includes the entire mate port. -/
inductive Cells (V : Type) (s : ℕ) (A : Type)
| done (x : A)
| probe (a : PortPair V s) (next : PortPair V s → Cells V s A)

namespace Cells
open Finset
variable {n s q : ℕ} {V A : Type}

def run (M : Matching V s) : Cells V s A → A × ℕ
| .done x => (x,0)
| .probe a f =>
  let r := run M (f (M.mate a))
  (r.1,r.2+1)

abbrev Slot (s : ℕ) := Fin s × Fin s

def scan (u : V) (cont : (Slot s → PortPair V s) → Cells V s A) :
    List (Slot s) → (Slot s → PortPair V s) → Cells V s A
| [],z => cont z
| i::l,z => .probe (u,i) fun a => scan u cont l (Function.update z i a)

theorem scanned (M : Matching V s) (u : V) (cont : (Slot s → PortPair V s) → Cells V s A)
    (l : List (Slot s)) (z : Slot s → PortPair V s)
    (h : ∀ i, i ∉ l → z i = M.row u i) :
    (scan u cont l z).run M =
    let r := (cont (M.row u)).run M
    (r.1,r.2+l.length) := by
  induction l generalizing z with
  | nil =>
    have e : z = M.row u := funext (fun i => h i (by simp))
    simp [scan,e]
  | cons i l ih =>
    have t : ∀ j, j ∉ l →
        Function.update z i (M.mate (u,i)) j = M.row u j := by
      intro j a
      by_cases b : j = i
      · subst j
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne b]
        exact h j (by simp [a,b])
    simp only [scan,run,ih _ t,List.length_cons,Nat.add_assoc]

variable [Fintype V] (rank : PortPair V s ↪ ℕ) (L : Bundle V s ≃ Vertex n)

open Classical in
noncomputable def decode (a : Probe n) (z : Slot s → PortPair V s) : ℕ :=
  if h : ∃ M : Matching V s, M.row (L.symm (Matching.atVertex a)).1 = z then
    (h.choose.expanded rank L).reply a
  else 0

theorem decode_row (a : Probe n) (M : Matching V s) :
    decode rank L a (M.row (L.symm (Matching.atVertex a)).1) =
      (M.expanded rank L).reply a := by
  unfold decode
  split
  · rename_i h
    exact Matching.one_row rank L _ M a h.choose_spec
  · rename_i h
    exact (h ⟨M,rfl⟩).elim

noncomputable def simulate : {q : ℕ} → Tree n A q → Cells V s A
| _, .done a => .done a
| _, .call a f =>
  let u := (L.symm (Matching.atVertex a)).1
  scan u (fun z => simulate (f (decode rank L a z))) univ.toList (fun i => (u,i))

theorem exact_cost (M : Matching V s) (T : Tree n A q) :
    (simulate rank L T).run M =
      let r := T.run (M.expanded rank L)
      (r.1,r.2*(s*s)) := by
  induction T with
  | done => simp [simulate,run,Tree.run]
  | call a f ih =>
    let u := (L.symm (Matching.atVertex a)).1
    have t : ∀ i, i ∉ (univ : Finset (Slot s)).toList →
        (u,i) = M.row u i := by simp
    rw [simulate,scanned M u _ _ _ t]
    simp only [u,decode_row,ih,Tree.run,length_toList,card_univ,Slot,Fintype.card_prod,
      Fintype.card_fin,Nat.add_mul,one_mul]

theorem probe_bound (M : Matching V s) (T : Tree n A q) :
    ((simulate rank L T).run M).2 ≤ q*(s*s) := by
  rw [exact_cost]
  exact Nat.mul_le_mul_right _ (T.cost _)

end Cells
end Spanning.Lower
