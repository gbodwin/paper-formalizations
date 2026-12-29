import Tape
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}

abbrev Edges := Pair → Prop
def project (c : Config) (d : ℕ) (S : Edges) (u v : Fin c.n) :=
  ∃ i j, S (i,j) ∧ item c d i = u.val ∧ item c d j = v.val
def Ink (c : Config) (d : ℕ) (m t : Mem) (S : Edges) :=
  ∀ u v : Fin c.n, selectedAt c t u v ↔ selectedAt c m u v ∨ project c d S u v

variable {S T U : Edges} {z : Cmd} {u' v' : Fin c.n}

theorem project_or (S T : Edges) :
    project c d (fun x => S x ∨ T x) u' v' ↔ project c d S u' v' ∨ project c d T u' v' := by
  simp only [project,or_and_right,exists_or]

theorem Ink.seq (p : Ink c d m t S) (q : Ink c d t u T)
    (h : ∀ x, U x ↔ S x ∨ T x) : Ink c d m u U := by
  intro a b
  rw [q,p,or_assoc,← project_or,show U=(fun x => S x ∨ T x) from funext fun x => propext (h x)]

theorem Ink.change (p : Ink c d m t S) (h : ∀ x, U x ↔ S x) : Ink c d m t U :=
  (show U=S from funext fun x => propext (h x)).symm ▸ p

theorem Ink.after (p : Ink c d m t S) (z : Cmd) (h : avoids 13 z = true) :
    Ink c d m (act c z t) S := by
  intro a b
  unfold selectedAt;rw [frame c z _ h];exact p a b

theorem Ink.before (h : avoids 13 z = true) (p : Ink c d (act c z m) t S) :
    Ink c d m t S := by
  intro a b;rw [p];unfold selectedAt;rw [frame c z _ h]

theorem Ink.reg (p : Ink c d m t S) (i v : ℕ) : Ink c d m (setReg c t i v) S := by
  intro a b
  unfold selectedAt setReg;rw [read_other (by decide : 0%256≠13%256)];exact p a b

theorem staticRow.fixed (p : staticRow c m d) (z : Cmd) (h1 : clear 1 z = true)
    (h3 : clear 3 z = true) (h2 : avoids 2 z = true) (h11 : avoids 11 z = true)
    (h12 : avoids 12 z = true) : staticRow c (act c z m) d :=
  ⟨p.1.act (space c) z h1 (by intro b hb;rcases hb with rfl|rfl|rfl <;> assumption),
    (reg_fixed (space c) _ _ h3).trans p.2⟩

theorem staticRow.reg (p : staticRow c m d) {r : ℕ} (hr : r ≤ 64) (ne : r≠1) (ne' : r≠3)
    (v : ℕ) : staticRow c (setReg c m r v) d :=
  ⟨p.1.reg (space c) hr ne v,(get_other (space c) hr ne').trans p.2⟩

theorem ink_emit (R : RangeOK c) (hd : d < slots c) (p : staticRow c m d)
    {a b : E} (hi : i < size c d) (hj : j < size c d) (ei : a.eval c m=i) (ej : b.eval c m=j) :
    Ink c d m (act c (emit (r 3) a b) m) (putEdge i j) := by
  intro u v
  rw [emit_pair R hd p hi hj ei ej]
  simp [project,putEdge,and_assoc]

theorem loopInv (c : Config) (r f : ℕ) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (body : E → Cmd) (P : ℕ → Mem → Prop) (init : P 0 m)
    (step : ∀ i < k, ∀ t, P i t → P (i+1) (act c (body (ShortcutRAM.r r)) (setReg c t r i))) :
    P k (act c (doFor r f bound body) m) := by
  simp only [act,doFor,Cmd.run,he,Nat.min_eq_right hk]
  suffices ∀ i ≤ k, P i (times c r ((body (ShortcutRAM.r r)).run c) m i).1 from this _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ => init
  | succ i ih => exact fun h => step i h _ (ih (by omega))

theorem ink_loop (r f : ℕ) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (body : E → Cmd) (P : ℕ → Mem → Prop) (init : P 0 m)
    (edges : ℕ → Edges)
    (step : ∀ i < k, ∀ t, P i t →
      let s := setReg c t r i
      let z := act c (body (ShortcutRAM.r r)) s
      P (i+1) z ∧ Ink c d s z (edges i)) :
    P k (act c (doFor r f bound body) m) ∧
      Ink c d m (act c (doFor r f bound body) m) (fun e => ∃ i < k, edges i e) := by
  apply loopInv c r f he hk body (fun j t => P j t ∧ Ink c d m t (fun e => ∃ i < j, edges i e))
  · exact ⟨init,by intro a b;simp [project]⟩
  rintro i hi t ⟨p,q⟩
  obtain ⟨next,h⟩ := step i hi t p
  refine ⟨next,(q.reg r i).seq h ?_⟩
  intro e
  constructor
  · rintro ⟨j,hj,mem⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact .inl ⟨j,lt,mem⟩
    exact .inr mem
  rintro (⟨j,hj,q⟩|q)
  · exact ⟨j,by omega,q⟩
  exact ⟨i,by omega,q⟩
end ShortcutRAM.Dense
