import Ledger
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)
open PathOutput (endpoint endpoint_even endpoint_odd)

def slots (seedMem : Mem) (_c : Config) := register seedMem 1
def rowLength (seedMem : Mem) (c : Config) (d : Nat) := word c (rd seedMem 11 d)
def item (seedMem : Mem) (c : Config) (d j : Nat) := word c (rd seedMem 12 (d*c.n+j))

structure RangeOK (seedMem : Mem) (c : Config) : Prop where
  width : slots seedMem c ≤ c.n
  lens : ∀ d < slots seedMem c, rowLength seedMem c d ≤ c.n
  labels : ∀ d < slots seedMem c, ∀ j < rowLength seedMem c d, item seedMem c d j < c.n

def Static (seedMem : Mem) (c : Config) (m : Mem) :=
  register m 1 = slots seedMem c ∧ ∀ b, (b=2 ∨ b=11 ∨ b=12) → ∀ z, rd m b z = rd seedMem b z

theorem Static.reg (h : Room c) (p : Static seedMem c m) {i : Nat} (hi : i ≤ 64) (hne : i ≠ 1)
    (z : Nat) : Static seedMem c (setReg c m i z) := by
  refine ⟨(get_other h hi hne).trans p.1,fun b hb j => ?_⟩
  exact (read_other (by rcases hb with rfl|rfl|rfl <;> decide : 0%256 ≠ b%256)).trans (p.2 b hb j)

theorem Static.act (h : Room c) (p : Static seedMem c m) (f : Cmd) (cl : clear 1 f = true)
    (safe : ∀ b, (b=2 ∨ b=11 ∨ b=12) → avoids b f = true) : Static seedMem c (ShortcutRAM.act c f m) :=
  ⟨(reg_fixed h _ _ cl).trans p.1,fun b hb i => (frame _ _ _ (safe b hb) i).trans (p.2 b hb i)⟩

def staticRow (seedMem : Mem) (c : Config) (m : Mem) (d : ℕ) := Static seedMem c m ∧ register m 3 = d

theorem readItem (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d)
    {a : E} (hi : i < rowLength seedMem c d) (ei : a.eval c m = i) :
    (vertex (r 3) a).eval c m = item seedMem c d i := by
  have h := space c
  have dd := hd.trans_le R.width
  rw [vertex,E.eval,eval_index h dd (hi.trans_le (R.lens d hd)) (small h dd (by decide) s.2)
    ei,s.1.2 12 (by decide)]
  rfl

theorem emit_pair (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d)
    {a b : E} (hi : i < rowLength seedMem c d) (hj : j < rowLength seedMem c d) (ei : a.eval c m = i)
    (ej : b.eval c m = j) (u v : Fin c.n) :
    selectedAt c (act c (emit (r 3) a b) m) u v ↔ selectedAt c m u v ∨
      i < j ∧ item seedMem c d i = u.val ∧ item seedMem c d j = v.val := by
  have h := space c
  have g : (a <ₛ b).eval c m = if i < j then 1 else 0 := by
    change word c (if a.eval c m < b.eval c m then 1 else 0) = _
    rw [ei,ej]
    split <;> exact h.fits (by omega)
  rw [emit,guard_act,g]
  by_cases e : i < j
  · have x := R.labels _ hd _ hi
    have y := R.labels _ hd _ hj
    rw [ite_eq_left e,ite_eq_right (by decide : ¬(1:ℕ)=0),store_act,eval_index h x y
        (readItem R hd s hi ei) (readItem R hd s hj ej)]
    have one : (1:E).eval c m = 1 := h.fits (x:=1) (by omega)
    simp only [selectedAt,read_write,h.fits (addr_le x y),one,h.fits (x:=1) (by omega),
      distinct y v.isLt,true_and,e]
    split
    · rename_i a; simp [a]
    · rename_i a; rw [or_iff_left a]
  simp [e]

def adjPrefix (seedMem : Mem) (c : Config) (d k : ℕ) (u v : Fin c.n) :=
  ∃ i < k, item seedMem c d i = u.val ∧ item seedMem c d (i+1) = v.val

theorem neighbors (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d) :
    ∀ u v : Fin c.n, selectedAt c (act c (consecutive (r 3)) m) u v ↔
      selectedAt c m u v ∨ adjPrefix seedMem c d (rowLength seedMem c d-1) u v := by
  have h := space c
  have dd := hd.trans_le R.width
  have lens := R.lens d hd
  have lenOK : (len (r 3)).eval c m = rowLength seedMem c d := by
    rw [len,E.eval,small h dd (by decide) s.2,s.1.2 11 (by decide)];rfl
  have e : (len (r 3)-1).eval c m = rowLength seedMem c d-1 := by
    rw [evalsub,lenOK,show (1:E).eval c m=1 from h.fits (x:=1) (by omega)]
    exact h.fits (by omega)
  let I (i : ℕ) (t : Mem) := staticRow seedMem c t d ∧ ∀ u v : Fin c.n,
    selectedAt c t u v ↔ selectedAt c m u v ∨ adjPrefix seedMem c d i u v
  suffices I (rowLength seedMem c d-1) (act c (consecutive (r 3)) m) from this.2
  apply bounded_loop c 4 _ e (by omega) (fun i => emit (r 3) i (i+1)) I
  · exact ⟨s,by simp [adjPrefix]⟩
  intro i hi t p
  let z := setReg c t 4 i
  have st : staticRow seedMem c z d := ⟨p.1.1.reg h (by decide) (by decide) i,
    (get_other h (by decide) (by decide)).trans p.1.2⟩
  refine ⟨⟨st.1.act h _ (by decide) (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide),
    (reg_fixed h _ _ (by decide)).trans st.2⟩,?_⟩
  intro u v
  have ei := small h (show i < c.n by omega) (d:=4) (by decide)
    (set_small h (by omega : i < c.n) t (by decide))
  have ej : (r 4+1).eval c z = i+1 := by
    rw [evaladd,ei,show (1:E).eval c z=1 from h.fits (x:=1) (by omega)]
    exact h.fits (by omega)
  have old : selectedAt c z u v ↔ selectedAt c t u v := by
    unfold selectedAt z setReg; rw [read_other (by decide : 0%256 ≠ 13%256)]
  rw [emit_pair R hd st (by omega : i < rowLength seedMem c d) (by omega : i+1 < rowLength seedMem c d) ei ej,old,p.2]
  simp only [Nat.lt_add_one_iff,Nat.le_refl,true_and,or_assoc]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨j,hj,mem⟩|mem)
    · exact ⟨j,by omega,mem⟩
    exact ⟨i,by omega,mem⟩
  · rintro ⟨j,hj,mem⟩
    rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with a|rfl
    · exact Or.inl ⟨j,a,mem⟩
    exact Or.inr mem

def oneRow (seedMem : Mem) (c : Config) (d : ℕ) (u v : Fin c.n) :=
  ∃ i j, Queue.emits c.n (rowLength seedMem c d) (i,j) ∧ item seedMem c d i = u.val ∧ item seedMem c d j = v.val

theorem oneRow_eq (c : Config) (d : ℕ) (u v : Fin c.n) :
    oneRow seedMem c d u v ↔ adjPrefix seedMem c d (rowLength seedMem c d-1) u v ∨
      ∃ i j, pending c.n (rowLength seedMem c d) (i,j) ∧ item seedMem c d i = u.val ∧ item seedMem c d j = v.val := by
  constructor
  · rintro ⟨i,j,h,mem⟩
    rcases h with ⟨eq,hj⟩|h
    · change i+1=j at eq; subst j; left
      exact ⟨i,by dsimp at hj;omega,mem⟩
    exact Or.inr ⟨i,j,h,mem⟩
  · rintro (⟨i,h,mem⟩|⟨i,j,h,mem⟩)
    · exact ⟨i,i+1,Or.inl ⟨rfl,by dsimp;omega⟩,mem⟩
    exact ⟨i,j,Or.inr h,mem⟩

def project (seedMem : Mem) (c : Config) (d : ℕ) (S : Edges) (u v : Fin c.n) :=
  ∃ i j, S (i,j) ∧ item seedMem c d i = u.val ∧ item seedMem c d j = v.val
def Ink (seedMem : Mem) (c : Config) (d : ℕ) (m t : Mem) (S : Edges) :=
  ∀ u v : Fin c.n, selectedAt c t u v ↔ selectedAt c m u v ∨ project seedMem c d S u v

variable {S T U : Edges} {z : Cmd} {u' v' : Fin c.n}

theorem project_or (S T : Edges) :
    project seedMem c d (fun x => S x ∨ T x) u' v' ↔ project seedMem c d S u' v' ∨ project seedMem c d T u' v' := by
  simp only [project,or_and_right,exists_or]

theorem Ink.seq (p : Ink seedMem c d m t S) (q : Ink seedMem c d t u T)
    (h : ∀ x, U x ↔ S x ∨ T x) : Ink seedMem c d m u U := by
  intro a b
  rw [q,p,or_assoc,← project_or,show U=(fun x => S x ∨ T x) from funext fun x => propext (h x)]

theorem Ink.change (p : Ink seedMem c d m t S) (h : ∀ x, U x ↔ S x) : Ink seedMem c d m t U :=
  (show U=S from funext fun x => propext (h x)).symm ▸ p

theorem Ink.after (p : Ink seedMem c d m t S) (z : Cmd) (h : avoids 13 z = true) :
    Ink seedMem c d m (act c z t) S := by
  intro a b
  unfold selectedAt;rw [frame c z _ h];exact p a b

theorem Ink.before (h : avoids 13 z = true) (p : Ink seedMem c d (act c z m) t S) :
    Ink seedMem c d m t S := by
  intro a b;rw [p];unfold selectedAt;rw [frame c z _ h]

theorem Ink.reg (p : Ink seedMem c d m t S) (i v : ℕ) : Ink seedMem c d m (setReg c t i v) S := by
  intro a b
  unfold selectedAt setReg;rw [read_other (by decide : 0%256≠13%256)];exact p a b

theorem staticRow.fixed (p : staticRow seedMem c m d) (z : Cmd) (h1 : clear 1 z = true)
    (h3 : clear 3 z = true) (h2 : avoids 2 z = true) (h11 : avoids 11 z = true)
    (h12 : avoids 12 z = true) : staticRow seedMem c (act c z m) d :=
  ⟨p.1.act (space c) z h1 (by intro b hb;rcases hb with rfl|rfl|rfl <;> assumption),
    (reg_fixed (space c) _ _ h3).trans p.2⟩

theorem staticRow.reg (p : staticRow seedMem c m d) {r : ℕ} (hr : r ≤ 64) (ne : r≠1) (ne' : r≠3)
    (v : ℕ) : staticRow seedMem c (setReg c m r v) d :=
  ⟨p.1.reg (space c) hr ne v,(get_other (space c) hr ne').trans p.2⟩

theorem ink_emit (R : RangeOK seedMem c) (hd : d < slots seedMem c) (p : staticRow seedMem c m d)
    {a b : E} (hi : i < rowLength seedMem c d) (hj : j < rowLength seedMem c d) (ei : a.eval c m=i) (ej : b.eval c m=j) :
    Ink seedMem c d m (act c (emit (r 3) a b) m) (putEdge i j) := by
  intro u v
  rw [emit_pair R hd p hi hj ei ej]
  simp [project,putEdge,and_assoc]

theorem ink_loop (r f : ℕ) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (body : E → Cmd) (P : ℕ → Mem → Prop) (init : P 0 m)
    (edges : ℕ → Edges)
    (step : ∀ i < k, ∀ t, P i t →
      let s := setReg c t r i
      let z := act c (body (ShortcutRAM.r r)) s
      P (i+1) z ∧ Ink seedMem c d s z (edges i)) :
    P k (act c (doFor r f bound body) m) ∧
      Ink seedMem c d m (act c (doFor r f bound body) m) (fun e => ∃ i < k, edges i e) := by
  apply loopInv c r f he hk body (fun j t => P j t ∧ Ink seedMem c d m t (fun e => ∃ i < j, edges i e))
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
end ShortcutRAM.Fast
