import FrontTape
namespace Steal.Single
open Code
variable {n : Nat} {M : TM} {a : Table} {x : Bits} {t : Poly}

def tracks (p : Prog) := (build [] 0 p).width
def script (p : Prog) : Script (tracks p) := lower (build [] 0 p)
def listing (p : Prog) := assembly (script p) 0 (script p).size
def compiler (M : TM) (p : Prog) := link M (listing p)
def duration (p : Prog) : Poly :=
  .mul (cost p) (.add (.mul (.c 4) (cost p)) (.c 10))
def budget (t : Poly) (p : Prog) := Poly.add (.add t (.c 1)) ((duration p).subst t)
theorem program (p : Prog) {b : Base} (h : Prefix b a) :
    Exec (script p) (view (tracks p) b reset [] 0)
      (view (tracks p) b reset (Tapes.stream (p.run a [])) 0) ((duration p).atN a.n) := by
  have c : Ctx a [] [] reset 0 :=
    ⟨fun _ _ => rfl,by simp,rfl,by simp [Valid]⟩
  have w : Small reset [] 0 := ⟨fun _ => Nat.le_refl _,Nat.le_refl _⟩
  exact ((buildOK h p c).lowered w (by omega : 0+(cost p).atN a.n ≤ (cost p).atN a.n)
    (Nat.le_refl _)).1

def Writes (m : Machine (Cell n)) (x y : Bits) (u : Nat) :=
  ∃ q : m.Q, ∃ z : Head (Cell n),
    Walk m (m.start,start n x) (q,z) u ∧ m.delta q z.get = none ∧
    ∀ i : Nat, (z.cells (z.pos+i)).out = y[i]?

theorem simulation (p : Prog) (h : M.outputs t x a) :
    Writes (compiler M p) x (Tapes.stream (p.run a [])) ((budget t p).atN x.length) := by
  obtain ⟨b,f,w⟩ := startCode (listing p) h
  have q := compile (program p f) (linked M (listing p))
  have l : (listing p).length = (script p).size := asmLen _ _ _
  rw [← l] at q
  obtain ⟨_,_,_,_,le⟩ := h
  have d := substitute t (duration p) _ _ le
  refine ⟨_,_,w.chain (q.more d),exitHalt _ _ _,?_⟩
  intro i
  change (sheet _ b _ _ (b.at0+↑(0:Nat)+i)).out = _
  rw [Int.natCast_zero,Int.add_zero]
  exact outAt b reset _ i

variable {A : Type} {m : Machine A} {s v w : State m} {i j : Nat}
theorem Walk.unique (u : Walk m s v i) (l : Walk m s w j)
    (h : m.delta v.1 v.2.get = none) (g : m.delta w.1 w.2.get = none) : v=w := by
  induction u generalizing j with
  | stop =>
    cases l with
    | stop => rfl
    | step e _ => rw [h] at e; contradiction
  | step e _ ih =>
    cases l with
    | stop => rw [g] at e; contradiction
    | step f r =>
      rw [e] at f; cases f; exact ih r h

theorem uniqueOutput {m : Machine (Cell n)} {y z : Bits}
    (h : Writes m x y i) (g : Writes m x z j) : y=z := by
  obtain ⟨q,a,w,k,d⟩ := h
  obtain ⟨r,b,u,l,e⟩ := g
  cases w.unique u k l
  apply List.ext_getElem?
  intro i
  exact (d i).symm.trans (e i)
end Steal.Single
