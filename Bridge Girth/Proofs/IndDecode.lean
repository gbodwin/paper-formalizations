import IndBoard
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}
variable {B : ∀ d, Row C G o d} {F : V × V → Piece V}

def expand (F : V × V → Piece V) (m : List (V × V)) := m.flatMap (fun e => (F e).word)
def bill (s : Scale R) (f : V × V → R) (F : V × V → Piece V) :=
  fun e => cost s f (F e).word

theorem expandCost (s : Scale R) (f : V × V → R) (F : V × V → Piece V) (m : List (V × V)) :
    cost s f (expand F m)=cost s (bill s f F) m := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change cost s f ((F e).word++expand F m)=s.add _ (cost s (bill s f F) m)
    rw [costJoin,ih];rfl

theorem Code.path (b : Code B H F) (pos : Positive C G) (p : Path H x y m) :
    Path G x y (expand F m) := by
  induction p with
  | nil => exact .nil _
  | @step x z y l i _ ih =>
    obtain ⟨⟨d,k⟩,h⟩ := b.decode _ i
    have a := ((B d).chain.valid pos k).1.1
    obtain ⟨j,g⟩ := Prod.mk.inj h
    rw [j,g] at a
    exact a.join ih

theorem Code.positive (b : Code B H F) (pos : Positive C G) (s : Scale R) (f : V × V → R)
    (eq : C=prices s f) : Positive (prices s (bill s f F)) H := by
  subst C
  intro e i h
  obtain ⟨⟨d,k⟩,_⟩ := b.decode _ i
  have a := ((B d).chain.valid pos k).1.1
  have p : (prices s f).le (F e).word [] := by
    have u : (prices s f).le (expand F [e]) [] := by
      change s.le (cost s f (expand F [e])) _
      rw [expandCost]; exact h
    simpa [expand] using u
  have g := a.zeroOnly pos p
  simp [Piece.word] at g

theorem Code.route (b : Code B H F) (c : Chain C G x y l L)
    (h : ∀ t∈L, Live B t) :
    Path H x y (L.map Piece.arc) ∧ expand F (L.map Piece.arc)=l := by
  induction c with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons t y l L _ _ _ _ ih =>
    obtain ⟨p,g⟩ := ih (fun _ i => h _ (List.mem_cons_of_mem _ i))
    obtain ⟨a,j⟩ := b.encode t (h _ (by simp))
    refine ⟨.step a p,?_⟩
    change (F t.arc).word ++ expand F (L.map Piece.arc)=_
    rw [j,g]

theorem Code.fixed (b : Code B H F) (pos : Positive C G) (c : Chain C G x y l L)
    (h : ∀ t∈L, Live B t) (p : Path H x y m) (le : C.le (expand F m) l) :
    m=L.map Piece.arc := by
  induction c generalizing m with
  | nil =>
    have z := (b.path pos p).zeroOnly pos le
    cases m with
    | nil => rfl
    | cons e m => simp [expand,Piece.word] at z
  | @cons t y l L a g first rest ih =>
    have alt := g.weaken (b.path pos p) le
    obtain ⟨w,eq⟩ := first _ alt
    cases m with
    | nil => contradiction
    | cons e m =>
      have mem := p.subset (show e∈e::m by simp)
      obtain ⟨i,j⟩ := b.decode e mem
      have key : (F e).key=t.key := (List.cons.inj eq).1
      have u := i.keyInj pos (h _ (by simp)) key
      have er : t.arc=e := u ▸ j
      subst e
      change C.le ((F t.arc).word++expand F m) _ at le
      rw [u] at le
      have lower : C.le (expand F m) l := (C.wrap _ _ t.word []).mp (by simpa using le)
      cases p with
      | step _ q =>
        exact congrArg (List.cons t.arc) (ih (fun _ i => h _ (List.mem_cons_of_mem _ i)) q lower)

end Bridge.Clean.Distance
