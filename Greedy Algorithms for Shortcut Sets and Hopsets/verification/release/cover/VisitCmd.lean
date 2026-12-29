import StateView
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

structure Limits (c : Config) (rev : Bool) (M : Pic) : Prop where
  depth : M.r2 ≤ 2*c.n
  marks : ∀ x, M.marks rev x ≤ 1
  count : rev=true → M.r8 ≤ 2*c.n
  last : rev=true → M.r2≠0 → M.r10<c.n ∧ M.b11 M.r10 < c.n

theorem bounds_size (b : Bounds V p) (le : V.length≤2*c.n) :
    p.live.length ≤ 2*c.n ∧ p.past.length ≤ 2*c.n ∧ p.edges.length ≤ 2*c.n := by
  have a := b.uniq.length_le_of_subset b.sub
  have d := b.count
  rw [Book.seen,List.length_append] at a d;omega

theorem Layout.limits (h : Layout rev k M u) (b : Bounds V u.log)
    (le : V.length ≤ 2*c.n) (lt : ∀ a∈V, a<c.n) : Limits c rev M := by
  obtain ⟨dep,_,count⟩ := bounds_size b le
  refine ⟨h.height ▸ dep,fun x => ?_,fun e => ?_,fun e ne => ?_⟩
  · rw [h.seen];split <;> decide
  · rw [(h.backward e).2.2.out.1];exact count
  have live : u.log.live ≠ [] := by rintro z;apply ne;rw [h.height,z];rfl
  have f := (h.backward e).2.2
  rw [f.root live,f.tip]
  exact ⟨lt _ (b.sub (b.current live).1),lt _ (b.sub (b.current live).2)⟩

set_option maxHeartbeats 800000 in
theorem enter_exact {A : E} (U : pic m=M) (h : Limits c rev M)
    (a : A.eval c m=x) (hx : x<c.n) :
    pic (act c (enter rev A) m)=M.visit rev x := by
  have dep := h.depth
  have z := small_word c (v:=x) (by omega)
  have r2 := small_word c (v:=M.r2) (by omega)
  have suc := small_word c (v:=M.r2+1) (by omega)
  have mark := h.marks x
  rw [enter,seq_act,hardware _ _ _ _ (by decide),a]
  by_cases e : M.marks rev x=0
  case neg =>
    have one : M.marks rev x=1 := by omega
    rw [Pic.visit,ite_eq_right e]
    cases rev
    · change M.b7 x=1 at one
      wire [U,z,one]
    change M.b12 x=1 at one
    wire [U,z,one]
  rw [Pic.visit,ite_eq_left e]
  cases rev with
  | false =>
    change M.b7 x=0 at e
    wire [U,z,e,r2,suc,Pic.grow]
  | true =>
    change M.b12 x=0 at e
    by_cases empty : M.r2=0
    · wire [U,z,e,empty,Pic.grow,Nat.zero_add]
    obtain ⟨l,t⟩ := h.last rfl empty
    have q := h.count rfl
    have b10 := small_word c (v:=M.r10) (by omega)
    have b11 := small_word c (v:=M.b11 M.r10) (by omega)
    have b8 := small_word c (v:=M.r8) (by omega)
    have inc := small_word c (v:=M.r8+1) (by omega)
    have d := small_word c (v:=2*M.r8) (by omega)
    have i := small_word c (v:=3+2*M.r8) (by omega)
    have j := small_word c (v:=4+2*M.r8) (by omega)
    wire [U,z,e,r2,suc,empty,b10,b11,b8,inc,d,i,j,Pic.grow,linkEdge,Pic.emit]

end ShortcutRAM.Components
