import Additive.Packing
namespace AdditiveLB
open Base
variable {V P : Type} {k : ℕ} (B : Base V P k)

theorem base_id (p q : P) (i j : Fin k) (s : B.pos p i = B.pos q j)
    (t : B.pos p (i.val+1) = B.pos q (j.val+1)) : p = q ∧ i = j := by
  have h := edge_owner B p q i j i.isLt j.isLt (by rw [s,t])
  subst q
  have u := congrArg (B.rank p) s
  rw [B.rank_eq _ _ i.isLt.le,B.rank_eq _ _ j.isLt.le] at u
  exact ⟨rfl,Fin.ext u⟩

theorem base_ne (p : P) (i : Fin k) : B.pos p i ≠ B.pos p (i.val+1) :=
  ((base_route B p (by have := i.isLt; omega)).step i i.isLt).ne

def code (a : Arc V P k) := s(origin B a, dest B a)

theorem arc_id : Function.Injective (code B) := by
  rintro ⟨h,p,i,v⟩ ⟨g,q,j,u⟩ e
  rcases Sym2.eq_iff.mp e with ⟨x,y⟩|⟨x,y⟩ <;>
    cases h <;> cases g <;> simp [origin,dest] at x y ⊢
  · have t := base_id B p q i j x.1 y.1
    exact ⟨t.1,t.2,x.2⟩
  · have t := base_id B p q i j x.2 y.2
    exact ⟨t.1,t.2,x.1⟩
  · exact base_ne B p i (x.1.trans y.1.symm)
  · exact base_ne B p i (x.2.trans y.2.symm)

def side (r : P × P) (i : ℕ) := s(rho B r i,rho B r (i+1))

theorem shared_step (r q : P × P) (i j : ℕ) (hi : i < 2*k) (hj : j < 2*k)
    (h : side B r i = side B q j) :
    ∃ a, origin B a = rho B r i ∧ dest B a = rho B r (i+1) ∧ hit a r ∧ hit a q := by
  obtain ⟨a,x,y,ha⟩ := arc_step B r i hi
  obtain ⟨b,u,v,hb⟩ := arc_step B q j hj
  have eq : code B a = code B b := by unfold code; rw [x,y,u,v]; exact h
  exact ⟨a,x,y,ha,(arc_id B eq).symm ▸ hb⟩

/-- Even two shared edges at arbitrary positions on the other route suffice,
provided they are consecutive on the first. Edges are unordered. -/
theorem two_path_disjoint (r q : P × P) (i j l : ℕ) (hi : i+1 < 2*k)
    (hj : j < 2*k) (hl : l < 2*k)
    (e : side B r i = side B q j) (f : side B r (i+1) = side B q l) : r = q := by
  obtain ⟨a,_,y,h,g⟩ := shared_step B r q i j (by omega) hj e
  obtain ⟨b,x,_,t,w⟩ := shared_step B r q (i+1) l hi hl f
  have a' := y.trans x.symm
  exact (hit_tag B a b r a' h t).symm.trans (hit_tag B a b q a' g w)
end AdditiveLB
