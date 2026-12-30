import Sequence41
set_option autoImplicit false
open Hierarchy.Hop Hierarchy.Hop.Weighted
namespace Ports
variable {V Q : Type} {G : Weighted V} {K l d N T i n m : ℕ} {A : G.Cells K}
  {P : A.Queries l Q} {q : Q} {x y u v : V} {a b : List (V × V)}

variable (R : Rail P q d N T x y)

theorem glue (inside : Inside A x y T (d+1)) (ht : 0<T)
    (localFix : ∀ i, i ≤ N → Fixed G (R.entry i) (R.exit i)) : Fixed G x y := by
  have run (i : ℕ) (h : i ≤ N) : Fixed G x (R.exit i) := by
    induction i with
    | zero => have z : Fixed G (R.entry 0) (R.exit 0) := localFix 0 h
              rw [R.first] at z;exact @z
    | succ i ih =>
      have lo : R.atLevel x ≤ i := by
        have e := R.index 0 (Nat.zero_le _)
        rw [R.first] at e;unfold Rail.atLevel;omega
      have hi : i < R.atLevel (R.exit (i+1)) := by
        unfold Rail.atLevel
        rw [R.same _ h,R.index _ h];omega
      intro a b p t
      obtain ⟨u,v,f,g,rfl⟩ := split R inside ht (.nil x) p (R.after h) lo hi
      obtain ⟨s,z,w,m,rfl⟩ := split R inside ht (.nil x) t (R.after h) lo hi
      rw [ih (by omega) f w,localFix _ h g m]
  have z : Fixed G x (R.exit N) := run N le_rfl
  rw [R.last] at z;exact @z

def Alone (A : G.Cells K) (d : ℕ) (x : V) := ∀ z, A.tag d x = A.tag d z → x=z

theorem spineFixed (hl : 2 ≤ l) (p : Spine P q d x y)
    (inside : Inside A x y ((2*l-1)^(d-1)) d)
    (first : Alone A (d-1) x) (last : Alone A (d-1) y) : Fixed G x y := by
  induction p with
  | leaf R =>
    exact glue R inside (by decide) (fun i h => same (A.atom (R.same i h).symm))
  | @node x y k hk R _ ih =>
    simp only [Nat.add_sub_cancel] at inside first last
    apply glue R inside (Nat.pow_pos (by omega))
    intro i g
    by_cases u : i=0
    · subst i
      have h := R.same 0 g
      rw [R.first] at h ⊢
      exact same (first _ h.symm)
    by_cases v : i=2*l
    · subst i
      have h := R.same _ g
      rw [R.last] at h ⊢
      exact same (last _ h).symm
    have g1 : i-1 < 2*l := by omega
    have g2 : i < 2*l := by omega
    have step (j : ℕ) (w : j < 2*l) :
        Alone A (k-1) (R.exit j) ∧ Alone A (k-1) (R.entry (j+1)) := by
      have a := inside (R.exit j) ⟨_,_,.join (R.before w.le) (R.localPath _ w.le),R.after w.le,
        Nat.pow_pos (by omega)⟩
      have b := inside (R.entry (j+1)) ⟨_,_,R.before w,.join (R.localPath _ w) (R.after w),
        Nat.pow_pos (by omega)⟩
      have n : A.tag k (R.exit j) ≠ A.tag k (R.entry (j+1)) := by
        intro e
        have h := R.index _ w
        rw [← e,R.same j w.le,R.index j w.le] at h;omega
      have z := a.trans b.symm
      constructor
      · apply A.portAtom (k-1) _ _ (.inl (R.cross _ w)) <;> simp only [show k-1+2=k+1 by omega,Nat.sub_add_cancel hk] <;> assumption
      apply A.portAtom (k-1) _ _ (.inr (R.cross _ w))
      · rw [Nat.sub_add_cancel hk];exact Ne.symm n
      rw [show k-1+2=k+1 by omega];exact z.symm
    have f := (step _ g1).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at f
    exact ih i (by omega) g2 (R.child inside g (Nat.pow_le_pow_right (by omega) (by omega)))
      f (step i g2).1

theorem uniqueShortest {W S : Type} {B : Box W S K} {D : Data B l Q}
    (hl : 2 ≤ l) (p : Valid D) (r : Q) :
    let x := B.port false (D.ask r false)
    let y := B.port true (D.ask r true)
    ∃! s, ∃ n, Trace B.graph x y n s ∧ B.graph.Shortest x y n := by
  have w := (p r).spine
  have h := D.positive
  have f : Fixed B.graph (B.port false (D.ask r false)) (B.port true (D.ask r true)) := spineFixed hl w (fun _ _ => B.cells.root _ _)
    (B.single false _ _ (by omega)) (B.single true _ _ (by omega))
  obtain ⟨a,t⟩ := spell w.direct.1
  refine ⟨a,⟨0,t,w.direct⟩,?_⟩
  rintro b ⟨n,u,v⟩
  have eq := Weighted.unique v w.direct
  subst n;exact f u t
end Ports
