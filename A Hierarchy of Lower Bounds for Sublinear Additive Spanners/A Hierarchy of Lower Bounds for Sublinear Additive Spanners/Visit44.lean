import Cross44
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
variable {V Q : Type} {G : Weighted V} {K l d N T i n m : ℕ} {A : G.Cells K}
  {P : A.Queries l Q} {q : Q} {x y u v : V}

theorem markPass (hl : 2≤l) (p : Spine P q d x y)
    (inside : Inside A x y ((2*l-1)^(d-1)) d)
    (first : Alone A (d-1) x) (last : Alone A (d-1) y)
    (r : Pass G x y u) (e : A.tag (i+1) u=A.tag (i+1) v)
    (n : A.tag i u ≠ A.tag i v) (hi : i<d) : P.hit q i (A.tag i u) := by
  induction p with
  | leaf R =>
    obtain rfl : i=0 := by omega
    exact (R.locate inside ⟨0,0,r.1,r.2,by decide⟩).2.2
  | @node x y k hk R _ ih =>
    simp only [Nat.add_sub_cancel] at inside first last
    obtain ⟨a,b,c⟩ := R.locate inside ⟨0,0,r.1,r.2,Nat.pow_pos (by omega)⟩
    by_cases g : i=k
    · subst i;exact c
    have w : i<k := by omega
    have eq : A.tag k u=A.tag k v := A.nested w e
    have bad {z} (j : Alone A k z) (t : A.tag k u=A.tag k z) : False := by
      have p := j u t.symm
      have q := j v (t.symm.trans eq)
      exact n (congrArg _ (p.symm.trans q))
    let m := R.atLevel u
    have pos : 0<m := by
      by_contra! h
      change A.tag k u=A.tag k (R.entry m) at b
      rw [Nat.eq_zero_of_le_zero h,R.first] at b
      exact bad first b
    have lim : m<2*l := by
      by_contra! h
      change A.tag k u=A.tag k (R.entry m) at b
      rw [show m=2*l from le_antisymm a h,← R.same _ le_rfl,R.last] at b
      exact bad last b
    have start := (singleCross hl hk R inside (m-1) (by omega)).2
    rw [Nat.sub_add_cancel pos] at start
    exact ih m pos lim (R.child inside lim.le (Nat.pow_le_pow_right (by omega) (by omega)))
      start (singleCross hl hk R inside _ lim).1
      (throughCell R inside (Nat.pow_pos (by omega)) pos lim r rfl) w

variable {W S : Type} {B : Box W S K} (D : Data B l Q)

def touches (q : Q) (d a : ℕ) :=
  ∃ u, Pass B.graph (B.port false (D.ask q false)) (B.port true (D.ask q true)) u ∧ B.cells.tag d u=a

def OwnPath (q : Q) (u v : W) :=
  ∃ d, B.cells.tag (d+1) u=B.cells.tag (d+1) v ∧ B.cells.tag d u≠B.cells.tag d v ∧
    touches D q d (B.cells.tag d u) ∧ touches D q d (B.cells.tag d v)

theorem pathToTable (hl : 2≤l) (p : Valid D) {u v : W}
    (h : OwnPath D q u v) : D.table.Own q u v := by
  obtain ⟨j,g,n,⟨z,r,b⟩,w,t,c⟩ := h
  have lt : j<K := lt_of_not_ge (fun a => n (B.cells.top a))
  have f := (p q).spine
  have a := D.positive
  have hit {x y} (m : Pass B.graph (B.port false (D.ask q false)) (B.port true (D.ask q true)) x)
      (e : B.cells.tag (j+1) x=B.cells.tag (j+1) y)
      (d : B.cells.tag j x≠B.cells.tag j y) := markPass hl f
    (fun _ _ => B.cells.root _ _) (B.single false _ _ (by omega))
    (B.single true _ _ (by omega)) m e d lt
  rw [← b,← c] at n
  have eq := (B.cells.up b).trans (g.trans (B.cells.up c).symm)
  exact ⟨j,g,by rwa [b,c] at n,b ▸ hit r eq n,c ▸ hit t eq.symm (Ne.symm n)⟩

end Ports
end
