import HandoffCursor
namespace DynamicSpanners.Regroup.Link
open Finset Buffered
variable {V : Type*} [LinearOrder V] [Fintype V]

def pulses (S : Finset V) (w : Engine V) : ℕ → Engine V
  | 0 => w
  | n+1 => pulse S (pulses S w n)

theorem pulses_ok (S : Finset V) (w : Engine V) (h : Clean w.scan) (n : ℕ) :
    let q := pulses S w n
    Clean q.scan ∧ target q = target w ∧ waitList S q = (waitList S w).drop n ∧
      q.core = ((waitList S w).take n).foldl (execute S) w.core := by
  induction n with
  | zero => simp [pulses,h]
  | succ n ih =>
    obtain ⟨c,t,d,f⟩ := ih
    obtain ⟨a,b,y,z⟩ := pulse_ok S _ c
    rw [d,List.drop_drop] at y
    refine ⟨a,b.trans t,y,z.trans ?_⟩
    rw [d,f,←List.foldl_append,←List.take_add]

structure Replica (V : Type*) where
  palette : Finset V
  machine : Engine V
  debt : ℕ

def boot (K d x : ℕ) (xs : List V) : Replica V :=
  let S := seed x xs d
  ⟨S,⟨imageOf S (view K (start V)),stopped V,[]⟩,0⟩

def tick (B P : ℕ) (w : Replica V) (z : Instr V) : Replica V :=
  let inc := if (tag z).1 ∈ w.palette ∨ (tag z).2 ∈ w.palette then Fintype.card V else 0
  ⟨w.palette,pulses w.palette (post w.machine z) (1+P),w.debt + inc - B⟩

variable (K d x B P : ℕ) (E : ℕ → Edge V)
def live (xs : List V) (t : ℕ) :=
  (tape K d E t).foldl (tick B P) (boot K d x xs)

theorem live_eq (xs : List V) (t : ℕ) :
    let w := live K d x B P E xs t
    let S := seed x xs d
    w.palette = S ∧ w.debt = debt (tags K d E) (draws (Fintype.card V) x d) B xs t ∧
    Clean w.machine.scan ∧ target w.machine = state K d E t ∧
    waitList S w.machine = queue (log K d E S) P t ∧
    w.machine.core = worker K d E S P t := by
  induction t with
  | zero =>
    refine ⟨rfl,rfl,?_,rfl,?_,rfl⟩
    · intro v;exact ⟨(v,v),.inl rfl⟩
    · simp [waitList,live,boot,Cursor.list,stopped,tape,queue,through,expand]
  | succ i ih =>
    obtain ⟨p,c,h,g,l,y⟩ := ih
    let w := live K d x B P E xs i
    let z := wire K d E i
    let S := seed x xs d
    have n : live K d x B P E xs (i+1) = tick B P w z := by
      unfold live tape
      rw [through,List.foldl_append];rfl
    have a : w.palette=S := p
    have debtEq : (tick B P w z).debt =
        debt (tags K d E) (draws (Fintype.card V) x d) B xs (i+1) := by
      have b : w.debt = _ := c
      rw [debt]
      simp only [tick,b,a,spike,marked,tags,S,seed,z]
      congr 3
    obtain ⟨clean,t,u,v⟩ := pulses_ok S (post w.machine z) h (1+P)
    obtain ⟨add,tar⟩ := post_ok S w.machine z
    rw [show target w.machine = _ from g,show waitList S w.machine = _ from l] at add
    have cur : target w.machine = state K d E i := g
    rw [cur] at tar
    rw [add] at u v
    rw [show (post w.machine z).core = worker K d E S P i from y] at v
    dsimp only
    rw [n]
    refine ⟨a,debtEq,?_,?_,?_,?_⟩ <;> simp only [tick,a]
    · exact clean
    · apply (t.trans tar).trans
      unfold state tape
      rw [through,List.foldl_append];rfl
    · exact u
    · apply v.trans
      unfold worker
      rw [through,List.foldl_append]
      rfl

def chooseLive (d : ℕ) : List (Replica V) → Graph V
  | [] => ∅
  | w::ws => if w.debt = 0 then output w.palette d w.machine.core else chooseLive d ws

theorem live_correct {K : ℕ} (hp : 0<K) (fit : K*B ≤ Fintype.card V*P)
    (i : ℕ) (us : List (List V)) {F : Book V} (ok : Success (tags K d E) d x B F (clock i) us) :
    let s := history K d E i
    let xs := select (tags K d E) d x B (clock i) us
    chooseLive d (us.map fun v => live K d x B P E v (clock i)) =
      answer (graph E i) (s.1.book K) (s.2.book K) (seed x xs d) d := by
  induction us with
  | nil => simp [Success] at ok
  | cons xs us ih =>
    obtain ⟨p,c,_,_,_,y⟩ := live_eq K d x B P E xs (clock i)
    dsimp only
    rw [List.map_cons,chooseLive,c,p,y]
    split
    next z =>
      simpa [select,z] using first_ready d E hp x B P i xs fit z
    next n =>
      have a : Success (tags K d E) d x B F (clock i) us := by
        refine ⟨?_,fun v m => ok.2 v (List.mem_cons_of_mem _ m)⟩
        obtain ⟨v,m,z⟩ := ok.1
        rcases List.mem_cons.mp m with rfl|b
        · exact False.elim (n z)
        · exact ⟨v,b,z⟩
      simpa [select,n] using ih a
end DynamicSpanners.Regroup.Link
