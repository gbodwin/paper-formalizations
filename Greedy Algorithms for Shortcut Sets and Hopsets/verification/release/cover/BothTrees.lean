import FirstTree
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

theorem fixed_bank (c : Config) (p : Cmd) (m : Mem) (a : ℕ) (h : avoids a p=true) :
    rd (act c p m) a = rd m a := funext (frame _ _ _ h)

theorem held_loop (c : Config) (m : Mem) (body : Cmd) (h : safeScratch 8 body=true)
    (i : ℕ) : rd (times c 9 (body.run c) m i).1 0 8 = rd m 0 8 := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [times]
    dsimp only
    exact (scratch c body _ h).trans (by rw [read_write,lit9,ite_eq_right
      (by decide : ¬(0%256=0%256 ∧ (9:ℕ)=8))];exact ih)

theorem held (c : Config) (m : Mem) :
    (pic (act c (walk false) m)).r8=(pic m).r8 := by
  simp only [pic,act,walk,doFor,Cmd.run]
  exact held_loop c m (step false) (by decide) _
def trees := walk false >>ₛ walk true

structure LinesReady (n l : ℕ) (es : List Edge) (M : Pic) (p : Book) : Prop where
  input : Source n l es M.b1
  fields : ReverseView M p
  bounds : Bounds (flatList es) p
  all : flatList es ⊆ p.seen
  proof : Nonempty (Lines (Raw es) (Raw (assembled p es)))

structure Kept (M T : Pic) : Prop where
  a : T.b1=M.b1
  b : T.b5=M.b5
  d : T.b6=M.b6
  e : T.b10=M.b10
  g : T.b11=M.b11
  j : T.b12=M.b12
  z : T.r8=M.r8

theorem keeps (c : Config) (m : Mem) : Kept (pic m) (pic (act c (walk false) m)) := by
  constructor <;> simp only [pic]
  all_goals first | exact fixed_bank c (walk false) m _ (by decide) | exact held c m

theorem begin_second {T : Pic} (h : Ready n l es es M) (kp : Kept M T)
    (dep : T.r2=0) (count : T.r4=xs.length) (ordered : Stack T.b9 xs) :
    ∃ A, Pool (flatList es) (flipNet (Raw es)) es.length A ∧
      Layout true es.length T ⟨.empty,xs,A⟩ := by
  obtain ⟨A,links,pool⟩ := h.backward
  have z := h.zero
  have empty : ReverseView T Book.empty := ⟨fun ne => False.elim (ne rfl),
    kp.e.trans z.boss,kp.g.trans z.tail,emptyOut (kp.z.trans z.count)⟩
  refine ⟨A,pool,⟨by rw [kp.a];exact h.input.2.2.1,dep,emptyStack,?_,?_,
    fun e => by contradiction,fun _ => ⟨count,ordered,empty⟩⟩⟩
  · simp [Pic.marks,kp.j,z.color,Book.empty,Book.seen]
  change Links true T.b1 T.b5 T.b6 _ A
  rwa [kp.a,kp.b,kp.d]

theorem second_dfs (d : Domain c (flatList es) es.length) (h : Ready n l es es M)
    (kp : Kept M (pic t)) (r : Forest (Raw es))
    (sub : V ⊆ flatList es) (all : flatList es ⊆ V) (le : V.length≤2*es.length)
    (rank : V.Pairwise (fun a b => r.leaveAt b≤r.leaveAt a))
    (dep : (pic t).r2=0) (count : (pic t).r4=V.length) (ordered : Stack (pic t).b9 V) :
    ∃ p, LinesReady n l es (pic (act c (walk true) t)) p := by
  obtain ⟨A,pool,mem⟩ := begin_second h kp dep count ordered
  obtain ⟨v,s,nil,cover,post⟩ := passes (f:=r.leaveAt) d sub all rank le pool
    (fun _ _ g => (end_mem g).1) mem
  have table : (pic (act c (walk true) t)).b1=(pic t).b1 := by
    simp only [pic];exact fixed_bank c (walk true) t 1 (by decide)
  exact ⟨v.log,⟨by rw [table,kp.a];exact h.input,(post.backward rfl).2.2,s.bounds,
    fun _ a => List.mem_append_right _ (cover a),lines_done r s nil cover (fun _ _ e => end_mem e)⟩⟩

theorem both_trees (d : Domain c (flatList es) es.length) (h : Ready n l es es (pic m)) :
    ∃ p, LinesReady n l es (pic (act c trees m)) p := by
  obtain ⟨r,V,sub,all,le,rank,dep,count,ordered⟩ := first_dfs d h
  rw [trees,seq_act]
  exact second_dfs d h (keeps c m) r sub all le rank dep count ordered
end ShortcutRAM.Components
