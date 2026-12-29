import PathDiscrepancy.Graphs
import PathDiscrepancy.Domain

/-! Appendix B, pp. 40–41. A shortcut joins retained endpoints exactly
when the old unique shortest path has no retained internal vertex. This
is the result of suppressing all deleted vertices on shortest routes. -/
namespace PathDiscrepancy.Shortcuts
open Finset Ordered
variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {T : V → V → List V} {Y : Finset V}

structure System (a : V → V → Prop) (w : V → V → R) (T : V → V → List V) : Prop where
  sym : ∀ x y, a x y → a y x
  weights : ∀ x y, w x y = w y x
  pos : ∀ x y, a x y → 0 < w x y
  shortest : ∀ x y, uniqueSimple a w x y (T x y)

def arc (T : V → V → List V) (Y : Finset V) (x y : V) :=
  x ∈ Y ∧ y ∈ Y ∧ retain Y (T x y) = [x,y]

def price (w : V → V → R) (T : V → V → List V) (x y : V) := cost w (T x y)

omit [DecidableEq V] in
theorem System.rev (h : System a w T) (x y : V) : T y x = (T x y).reverse := by
  have h1 := h.shortest x y
  have h2 := h.shortest y x
  exact (geodesic h.pos h2).eq ((geodesic h.pos h1).rev h.sym h.weights) h2.1.1 h2.1.2.1
    (by rw [List.head?_reverse,h1.1.2.1]) (by rw [List.getLast?_reverse,h1.1.1])

theorem System.symmetric (h : System a w T) (x y : V) (k : arc T Y x y) :
    arc T Y y x := by
  refine ⟨k.2.1,k.1,?_⟩
  rw [h.rev]
  have eq : retain Y (T x y).reverse = (retain Y (T x y)).reverse := by simp [retain]
  rw [eq,k.2.2]
  rfl

omit [DecidableEq V] in
theorem System.prices (h : System a w T) (x y : V) : price w T x y = price w T y x := by
  rw [price,price,h.rev x y,cost_reverse w h.weights]

theorem System.positive (h : System a w T) (x y : V) (k : arc T Y x y) :
    0 < price w T x y := by
  have chain := (h.shortest x y).1.2.2
  have eq := k.2.2
  unfold price
  generalize T x y = p at eq chain ⊢
  cases p with
  | nil => simp [retain] at eq
  | cons u t =>
    cases t with
    | nil => by_cases mem : u ∈ Y <;> simp [retain,mem] at eq
    | cons v t =>
      obtain ⟨e,g⟩ := List.isChain_cons_cons.mp chain
      exact add_pos_of_pos_of_nonneg (h.pos u v e)
        (Drawing.walk_nonneg (w := w) (fun i j f => (h.pos i j f).le) g)

omit [IsStrictOrderedRing R] in
theorem System.expansion (h : System a w T) (Y : Finset V) :
    Substitution a (arc T Y) w (price w T) Y :=
  ⟨fun _ _ k => ⟨k.1,k.2.1⟩, fun x y k => ⟨T x y,(h.shortest x y).1,k.2.2,rfl⟩⟩

omit [DecidableEq V] in
theorem System.identify (h : System a w T) {x y : V} {p : List V}
    (g : Geodesic a w p) (e : Ends p x y) : T x y = p :=
  (geodesic h.pos (h.shortest x y)).eq g (h.shortest x y).1.1 (h.shortest x y).1.2.1 e.1 e.2

theorem System.suppress (h : System a w T) {x y : V} {p : List V}
    (hx : x ∈ Y) (hy : y ∈ Y) (g : Geodesic a w p) (e : Ends p x y) :
    route (arc T Y) x y (retain Y p) ∧ cost (price w T) (retain Y p) = cost w p := by
  generalize eq : p.length = n
  induction n using Nat.strong_induction_on generalizing x y p with
  | h n ih =>
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp e.1
    cases t with
    | nil =>
      have same : x = y := Option.some.inj e.2
      subst y
      simp [route,retain,hx,cost]
    | cons u t =>
      have last := e.2
      rw [List.getLast?_cons_cons] at last
      obtain ⟨d,ed⟩ := List.getLast?_eq_some_iff.mp last
      rw [ed] at g e eq ⊢
      by_cases m : ∃ z ∈ d, z ∈ Y
      · obtain ⟨z,hz,keep⟩ := m
        obtain ⟨l,r,rfl⟩ := List.append_of_mem hz
        let b := x::(l ++ [z])
        let c := z::(r ++ [y])
        have gb : Geodesic a w b := g.infix ⟨[],r ++ [y],by simp [b]⟩
        have gc : Geodesic a w c := g.infix ⟨x::l,[],by simp [c]⟩
        have eb : Ends b x z := ⟨rfl,List.getLast?_eq_some_iff.mpr ⟨x::l,rfl⟩⟩
        have ec : Ends c z y := ⟨rfl,List.getLast?_eq_some_iff.mpr ⟨z::r,rfl⟩⟩
        have rb : route a x z b := ⟨eb.1,eb.2,gb.chain⟩
        have rc : route a z y c := ⟨ec.1,ec.2,gc.chain⟩
        obtain ⟨ub,pb⟩ := ih b.length (by simp [b] at eq ⊢; omega) hx keep gb eb rfl
        obtain ⟨uc,pc⟩ := ih c.length (by simp [c] at eq ⊢; omega) keep hy gc ec rfl
        have join : glue b c = x::((l ++ z::r) ++ [y]) := by
          change glue ((x::l) ++ [z]) (z::(r ++ [y])) = _
          rw [glue_eq]
          simp
        rw [← join,retain_glue rb rc keep]
        exact ⟨route_glue ub uc,by rw [cost_glue _ ub uc,pb,pc,cost_glue _ rb rc]⟩
      have nil : retain Y d = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        exact fun a => m ⟨z,hz,of_decide_eq_true a⟩
      have short : retain Y (x::(d ++ [y])) = [x,y] := by
        unfold retain at nil ⊢
        simp [hx,hy,nil]
      have edge : arc T Y x y := ⟨hx,hy,by rw [h.identify g e,short]⟩
      rw [short]
      exact ⟨⟨rfl,rfl,List.isChain_cons_cons.mpr ⟨edge,.singleton _⟩⟩,
        by simp only [cost,add_zero,price,h.identify g e]⟩

end PathDiscrepancy.Shortcuts
