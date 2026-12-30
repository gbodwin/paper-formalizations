import IndPad
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}
variable {B : ∀ d, Row C G o d} {F : V × V → Piece V}
variable {A : List (V × V)} {W : ∀ d, Row (prices s f) G o d}

theorem unitPos (u : DenseScale s) {b : R} (i : ¬s.le b s.zero) (G : List (V × V)) :
    Positive (prices s (fun _ => b)) G := by
  intro e _ g
  change s.le (s.add b s.zero) s.zero at g
  rw [u.comm,s.left] at g
  contradiction

theorem unitUse (u : DenseScale s) {b : R} (i : ¬s.le b s.zero) (w : x≠y)
    (h : Path H x y l) (t : (prices s (fun _ => b)).le l [(x,y)]) : (x,y)∈H := by
  cases h with
  | nil => contradiction
  | @step x z y l m g =>
    change s.le (s.add b (cost s (fun _ => b) l)) (s.add b s.zero) at t
    have r := g.zeroOnly (unitPos u i H) ((s.preAdd _ _ _).mp t)
    subst l; cases g; exact m

theorem pairFloor (u : DenseScale s) (dp : DP s (attained s) n p k) (fit : p≤n*n) :
    min p (n*n-n) ≤ k := by
  let X := List.range n
  let S := square X
  let P := fun e : Nat × Nat => e.1≠e.2
  let E := select S P
  let L := E.take p
  have g : S.Nodup := gridND List.nodup_range List.nodup_range
  have q : L.Sublist E := List.take_sublist _ _
  have nd := q.nodup (sub.nodup g)
  have a : Within L X := fun _ j => squareMem.mp (sel.mp (q.subset j)).1
  have loops : count S (fun x => ¬P x) ≤ X.length := by
    apply cardMap (f:=Prod.fst) (sub.nodup g)
    · intro e j;exact (squareMem.mp (sel.mp j).1).1
    intro e i d j eq
    have he : e.1=e.2 := Classical.byContradiction (sel.mp i).2
    have hd : d.1=d.2 := Classical.byContradiction (sel.mp j).2
    exact Prod.ext eq (he.symm.trans (eq.trans hd))
  have le := part S P
  rw [show S.length=n*n by simp [S,X,squareSize]] at le
  rw [show X.length=n by simp [X]] at loops
  have sz : E.length = count S P := rfl
  obtain ⟨b,i⟩ := u.unit
  obtain ⟨H,_,h,t⟩ := atMost dp fit nd nd a a (by rw [show L.length=min p E.length from List.length_take]; omega) (unitPos u i L)
  have inc' : L ⊆ H := by
    rintro ⟨x,y⟩ j
    obtain ⟨_,m,v⟩ := h (x,y) j [(x,y)] (.step j (.nil _))
    exact unitUse u i (sel.mp (q.subset j)).2 m v
  have z := Nat.le_trans (nd.length_le_of_subset inc') t
  rw [show L.length=min p E.length from List.length_take] at z
  omega

theorem pairHalf (u : DenseScale s) (dp : DP s (attained s) n p k)
    (fit : p≤n*n) (hn : 2≤n) : p≤2*k := by
  have a := pairFloor u dp fit
  have b := Nat.mul_le_mul_left n hn
  rw [Nat.mul_two] at b
  omega

theorem equivalent35 (u : DenseScale s) (d : Translations s)
    (dp : DP s (attained s) n p k) (fit : p≤n*n) (T i : Nat) :
    T ≤ i*k ↔ ∃ m, Witness33 s n p m ∧ T ≤ i*m := by
  refine ⟨fun le => ⟨k,lemma33 u d dp,le⟩,?_⟩
  rintro ⟨m,a,b⟩
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (maximal dp fit a))

theorem plusRows (u : DenseScale s) (dp : DP s (attained s) n p k) (fit : p≤n*n)
    (hn : 2≤n) (w : Witness33 s n p j) (le : T ≤ i*(j+p)) : T ≤ (3*i)*k := by
  have a := pairHalf u dp fit hn
  have b := maximal dp fit w
  apply Nat.le_trans le
  rw [Nat.mul_comm 3,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Bridge.Clean.Distance
