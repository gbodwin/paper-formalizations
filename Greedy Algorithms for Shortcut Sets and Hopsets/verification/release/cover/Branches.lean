import VisitCmd
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def safeScratch (i : ℕ) : Cmd → Bool
  | .store b a _ => b%256 != 0 || match a with
    | .lit n => decide (n ≤ 64) && n != i
    | _ => false
  | .seq p q => safeScratch i p && safeScratch i q
  | .guard _ p => safeScratch i p
  | .loop .. => false

theorem scratch (c : Config) (z : Cmd) (m : Mem) (h : safeScratch i z=true) :
    rd (act c z m) 0 i = rd m 0 i := by
  induction z generalizing m with
  | store b a x =>
    rw [store_act]
    by_cases hb : b%256=0
    · cases a <;> simp [safeScratch,hb] at h
      rename_i n
      have s := small_word c (v:=n) (by have := h.1;omega)
      rw [read_write,E.eval,s,s,ite_eq_right (fun p => h.2 p.2)]
    exact read_other hb
  | seq a b ih ig =>
    simp only [safeScratch,Bool.and_eq_true] at h
    rw [seq_act,ig _ h.2,ih _ h.1]
  | guard e p ih =>
    rw [guard_act];split
    · rfl
    exact ih _ h
  | loop => contradiction

def advance (rev : Bool) :=
  store (if rev then 6 else 4) (r 7) (atWord (if rev then 5 else 3) (r 6)) >>ₛ
  enter rev ((if rev then fromAt else toAt) (r 6))

def decideArc (rev : Bool) :=
  guard (r 6 =ₛ 0) (retire rev) >>ₛ guard (r 6) (advance rev)

def active (rev : Bool) :=
  put 7 (atWord 8 (r 2)) >>ₛ put 6 (atWord (if rev then 6 else 4) (r 7)) >>ₛ decideArc rev

theorem empty_step (U : pic m=M) (empty : M.r2=0) (rev : Bool) :
    ∃ t, pic t=M ∧ act c (step rev) m = act c (nextSeed rev) t := by
  let z := wr c m 0 11 0
  have eq : act c (put 11 (r 2)) m=z := by unfold z;wire [U,empty]
  have v : (r 11 =ₛ 0).eval c z=1 := by unfold z;wire []
  have e : (r 11).eval c (act c (nextSeed rev) z)=0 := by
    change word c (rd (act c _ _) 0 11)=0
    rw [scratch c (nextSeed rev) z (by cases rev <;> decide)]
    unfold z;wire []
  refine ⟨z,by rw [show pic z=pic m from reg11 _ _ _,U],?_⟩
  change act c (put 11 (r 2) >>ₛ guard (r 11 =ₛ 0) (nextSeed rev) >>ₛ
    guard (r 11) (active rev)) m = _
  rw [seq_act,eq,seq_act,guard_act c _ _ z,v,ite_eq_right (by decide : ¬(1:ℕ)=0),guard_act,e,ite_eq_left rfl]

theorem live_step (U : pic m=M) (dep : M.r2≤2*c.n) (ne : M.r2≠0)
    (top : M.b8 M.r2=x) (hx : x<c.n) (front : M.front rev x=j) (hj : j≤c.n) :
    ∃ t, pic t=M ∧ rd t 0 7=x ∧ rd t 0 6=j ∧ act c (step rev) m = act c (decideArc rev) t := by
  let z := wr c m 0 11 M.r2
  let v := wr c z 0 7 x
  let w := wr c v 0 6 j
  have a := small_word c (v:=M.r2) (by omega)
  have b := small_word c (v:=x) (by omega)
  have d := small_word c (v:=j) (by omega)
  have r2 : act c (put 11 (r 2)) m=z := by unfold z;wire [U,a]
  have r11 : (r 11 =ₛ 0).eval c z=0 := by unfold z;wire [a,ne]
  have go : (r 11).eval c z=M.r2 := by unfold z;wire [a]
  have get : act c (put 7 (atWord 8 (r 2))) z=v := by unfold v z;wire [U,a,top,b]
  have look : act c (put 6 (atWord (if rev then 6 else 4) (r 7))) v=w := by
    unfold w v z
    cases rev
    · change M.b4 x=j at front;wire [U,b,front,d]
    change M.b6 x=j at front;wire [U,b,front,d]
  refine ⟨w,by unfold w v z;wire [U],by unfold w v;wire [b],by unfold w;wire [d],?_⟩
  change act c (put 11 (r 2) >>ₛ guard (r 11 =ₛ 0) (nextSeed rev) >>ₛ
    guard (r 11) (active rev)) m = _
  rw [seq_act,r2,seq_act,guard_act c _ _ z,r11,ite_eq_left rfl,guard_act,go,ite_eq_right ne,
    active,seq_act,get,seq_act,look]

end ShortcutRAM.Components
