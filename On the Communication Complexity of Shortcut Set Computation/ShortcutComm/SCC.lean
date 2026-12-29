import ShortcutComm.Merge
import Mathlib.Tactic.Ring

/-! The public update in Lemma 26 consumes one pair of messages. Higher
vertices are finished individually for the proof of the invariant. No
additional message is used when finishing this whole stack suffix. -/

namespace ShortcutComm.SCC
open Protocol
noncomputable section

abbrev Config (V : Type) := State V × List V

variable {V : Type} [DecidableEq V] {x y : V} {s : State V} {p : List V}
  {G A B : Graph V} {a : Option (V × V)}

def act (s : State V) (x y : V) (p : List V) : Config V :=
  if hy : y ∈ p then
    let parts := List.append_of_mem hy
    let q := parts.choose
    let r := parts.choose_spec.choose
    (merge s (x :: q).toFinset y,y :: r)
  else (s,y :: x :: p)

theorem act_spec (h : OK G s (x :: p)) (hy : y ∈ s.live) (e : cond s.rep G x y) :
    let t := act s x y p
    OK G t.1 t.2 ∧ potential t.1 t.2 < potential s (x :: p) := by
  unfold act
  split
  · rename_i hm
    have he := (List.append_of_mem hm).choose_spec.choose_spec
    have hh : OK G s ((x :: (List.append_of_mem hm).choose) ++
        y :: (List.append_of_mem hm).choose_spec.choose) := by
      rw [List.cons_append,←he]
      exact h
    have hc := hh.contract e
    rw [List.cons_append,←he] at hc
    exact hc
  · rename_i hn
    have ha : y ∉ x :: p := fun H => (List.mem_cons.mp H).elim (Ne.symm e.1) hn
    exact h.push hy ha (fun z q eq => by cases eq; exact e)

variable [Fintype V]

def respond (a : Option (V × V)) : State V → List V → Config V
  | s, [] => (s,[])
  | s, x :: p =>
    if a.map Prod.fst = some x then act s x ((a.map Prod.snd).getD x) p
    else respond a (pop s x) p

theorem respond_spec (h : OK G s p) (ha : Pick G s.rep s.live p a) :
    let t := respond a s p
    OK G t.1 t.2 ∧ potential t.1 t.2 ≤ potential s p ∧
      (p ≠ [] → potential t.1 t.2 < potential s p) := by
  induction p generalizing s with
  | nil => exact ⟨h,le_rfl,fun hn => (hn rfl).elim⟩
  | cons x p ih =>
    cases ha with
    | send hy e =>
      obtain ⟨h1,h2⟩ := act_spec h hy e
      simp only [respond,Option.map_some,↓reduceIte,Option.getD_some]
      exact ⟨h1,le_of_lt h2,fun _ => h2⟩
    | skip he ha =>
      have hn : a.map Prod.fst ≠ some x :=
        fun eq => (List.nodup_cons.mp h.simple).1 (ha.tail_mem eq)
      obtain ⟨hp,hl⟩ := h.pop he
      obtain ⟨ht,hc,_⟩ := ih hp ha
      simp only [respond,hn,↓reduceIte]
      exact ⟨ht,le_trans hc (le_of_lt hl),fun _ => lt_of_le_of_lt hc hl⟩

def step (s : State V) : List V → Protocol (Graph V) (Graph V) (Config V)
  | [] => if hu : s.live.Nonempty then done (s,[hu.choose]) else done (s,[])
  | x :: p => (poll s.rep s.live (x :: p)).map fun e => respond e s (x :: p)

theorem step_spec (h : OK (A ⊔ B) s p) (hl : s.live.Nonempty) :
    let t := (step s p).out A B
    OK (A ⊔ B) t.1 t.2 ∧ potential t.1 t.2 < potential s p ∧
    (step s p).cost A B ≤ 4 * Nat.clog 2 (Fintype.card V + 1) := by
  cases p with
  | nil =>
    simp only [step,hl,↓reduceDIte,out_done,cost_done]
    obtain ⟨h1,h2⟩ := h.push hl.choose_spec (by simp) (by simp)
    exact ⟨h1,h2,Nat.zero_le _⟩
  | cons x p =>
    obtain ⟨he,hc⟩ := poll_spec s.rep s.live h.simple A B
    obtain ⟨ht,_,hd⟩ := respond_spec h he
    simp only [step,out_map,cost_map]
    exact ⟨ht,hd (by simp),hc⟩

def loop : ℕ → State V → List V → Protocol (Graph V) (Graph V) (V → V)
  | 0, s, _ => done s.rep
  | k+1, s, p =>
    if s.live.Nonempty then (step s p).bind fun t => loop k t.1 t.2 else done s.rep

theorem loop_spec (h : OK (A ⊔ B) s p) (k : ℕ) (hk : potential s p ≤ k) :
    Partition (A ⊔ B) ((loop k s p).out A B) ∧
      (loop k s p).cost A B ≤ k * (4 * Nat.clog 2 (Fintype.card V + 1)) := by
  induction k generalizing s p with
  | zero =>
    have hp := h.length_le
    unfold potential at hk
    have he : s.live = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨h.finish he,Nat.zero_le _⟩
  | succ k ih =>
    rw [loop]
    split
    · rename_i hl
      obtain ⟨ht,hd,hc⟩ := step_spec h hl
      obtain ⟨hr,hb⟩ := ih ht (by omega)
      rw [out_bind,cost_bind,Nat.succ_mul k]
      exact ⟨hr,by omega⟩
    · rename_i hn
      exact ⟨h.finish (Finset.not_nonempty_iff_eq_empty.mp hn),Nat.zero_le _⟩

def scc (V : Type) [DecidableEq V] [Fintype V] :=
  loop (2 * Fintype.card V) (start V) []

/-- Lemma 26. The returned map classifies every pair by mutual reachability.
The stars themselves need no communication. -/
theorem scc_spec (A B : Graph V) :
    Partition (A ⊔ B) ((scc V).out A B) ∧
    (scc V).cost A B ≤ 8 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) := by
  obtain ⟨hp,hc⟩ := loop_spec (start_ok (A ⊔ B)) (2 * Fintype.card V)
    (by simp [potential,start])
  exact ⟨hp,le_trans hc (le_of_eq (by ring))⟩

end
end ShortcutComm.SCC
