import PairTwo.Output
import AllEight.Mean
open Finset
namespace WA.Exec.Nine
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {F A : Ed V}
  {x y : V} {i j k : ℕ} {a : ℝ} {Z : Finset V}
local notation "n" => Fintype.card V

structure Piece (V : Type) where
  tip : V
  paid : Ed V
  nodes : Finset V
  rest : Ed V

def nextVertex (A : Ed V) (x : V) : V :=
  let U := univ.filter (fun y => s(x,y) ∈ A)
  if h : U.Nonempty then U.min' h else x

def stop (A : Ed V) (x : V) : Piece V := ⟨x,∅,{x},A⟩

def extend (x y : V) (p : Piece V) : Piece V :=
  ⟨p.tip,insert s(x,y) p.paid,insert x p.nodes,p.rest⟩

/-- Stop just before the first omission beyond the budget. -/
def front (F : Ed V) : ℕ → V → Ed V → ℕ → Piece V
  | 0, x, A, _ => stop A x
  | k+1, x, A, j =>
    let y := nextVertex A x
    let c := if s(x,y) ∈ F then 0 else 1
    if c ≤ j then extend x y (front F k y (A.erase s(x,y)) (j-c)) else stop A x

theorem uniqueStep {z : V} (p : Path G F y z a i A Z) (hx : x ∉ Z) :
    nextVertex (insert s(x,y) A) x = y := by
  let U := univ.filter fun v : V => s(x,v) ∈ insert s(x,y) A
  have ne : U.Nonempty := ⟨y,by simp [U]⟩
  unfold nextVertex
  dsimp only
  rw [dite_eq_left ne]
  have mem := (mem_filter.mp (min'_mem U ne)).2
  rcases mem_insert.mp mem with eq|e
  · rcases Sym2.eq_iff.mp eq with ⟨_,h⟩|⟨h,l⟩
    · exact h
    exact l.trans h
  exact (hx (p.both e).1).elim

/-- A certificate records the actual prefix and the unprocessed suffix, including
an omitted edge at the stopping vertex, even when the budget was zero. -/
def Cut (G : Graph V) (F : Ed V) (x y : V) (a : ℝ) (i j : ℕ) (A : Ed V) (r : Piece V) :=
  ∃ b c m U, Path G F x r.tip b j r.paid r.nodes ∧ Path G F r.tip y c m r.rest U ∧
    a = b+c ∧ i = j+m ∧ A = r.paid ∪ r.rest ∧ ∃ v, s(r.tip,v) ∈ G.E ∧ s(r.tip,v) ∉ F

theorem front_spec (p : Path G F x y a i A Z) (t : Tight G x y a)
    (h : j < i) (fuel : #Z ≤ k) : Cut G F x y a i j A (front F k x A j) := by
  induction p generalizing j k with
  | nil => omega
  | @step x y z a i A Z e p ih =>
    have hx : x ∉ Z := by
      intro m
      obtain ⟨_,_,_,_,_,_,_,_,l,r,eq,_⟩ := p.cut m
      linarith [t _ (r.use r.sub),l.nn,G.pos _ e]
    have hn : s(x,y) ∉ A := fun m => hx (p.both m).1
    have sz : #(insert x Z) ≤ k := by convert fuel using 2; ext; simp
    rw [card_insert_of_notMem hx] at sz
    cases k with
    | zero => omega
    | succ k =>
      suffices aux : Cut G F x z (G.w s(x,y) + a) (miss F s(x,y) + i) j (insert s(x,y) A)
          (front F (k+1) x (insert s(x,y) A) j) by
        convert aux using 1
        · ext; simp
        · congr 1; ext; simp
      rw [front]
      rw [uniqueStep p hx,erase_insert hn]
      let d := if s(x,y) ∈ F then 0 else 1
      have eq : miss F s(x,y) = d := by simp [d,miss]
      rw [eq] at h ⊢
      by_cases ok : d ≤ j
      · rw [ite_eq_left ok]
        have tt : Tight G y z a := fun b w => by linarith [t _ ((Can.edge e e).add w)]
        obtain ⟨b,c,m,U,l,r,ab,im,ar,v,ev,nv⟩ := ih tt (show j-d < i by omega) (show #Z ≤ k by omega)
        have left := Path.step e l
        rw [eq,show d+(j-d) = j by omega] at left
        refine ⟨G.w s(x,y)+b,c,m,U,?_,r,by linarith,by omega,?_,v,ev,nv⟩
        · convert left using 1 <;> first | rfl | (ext; simp [extend,d])
        simp only [extend,insert_union]
        rw [← ar]
      · rw [ite_eq_right ok]
        have bad : s(x,y) ∉ F := fun m => ok (by simp [d,m])
        have zj : j = 0 := by simp [d,bad] at ok; omega
        subst j
        have tail := Path.step e p
        rw [eq] at tail
        refine ⟨0,G.w s(x,y)+a,d+i,insert x Z,.nil _,?_,by simp,by simp,by simp [stop],y,e,bad⟩
        convert tail using 1 <;> first | rfl | (ext; simp [stop])

end WA.Exec.Nine
