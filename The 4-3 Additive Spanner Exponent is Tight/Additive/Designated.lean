import Additive.Turns

/-! Exact designated turns. The original proof of the main results charges
a possibly larger class of turns. Here the canonical arcs alone suffice. -/
namespace AdditiveLB.Exact
open Base SimpleGraph Classical
noncomputable section
variable {V P : Type} {k : ℕ} (B : Base V P k) (r : P × P)

/-- The oriented arc traversed at index i of the product path. -/
def traverses (a : Arc V P k) (i : ℕ) :=
  i < 2*k ∧ origin B a = rho B r i ∧ dest B a = rho B r (i+1)

def marked (a : Arc V P k) := ∃ i, traverses B r a i

theorem owns {a : Arc V P k} (h : marked B r a) : hit a r := by
  obtain ⟨i,hi,u,v⟩ := h
  obtain ⟨b,x,y,hb⟩ := arc_step B r i hi
  have e := arc_id B (a₁ := a) (a₂ := b) (by unfold code; rw [u,v,x,y])
  exact e.symm ▸ hb

theorem markX (i : Fin k) : marked B r (X B r i) := by
  refine ⟨2*i.val,by omega,?_,?_⟩ <;>
    simp [origin,dest,X,rho,show (2*i.val)%2 = 0 by omega,show (2*i.val+1)%2 = 1 by omega,
      show (2*i.val+1)/2 = i.val by omega,show (2*i.val+1+1)/2 = i.val+1 by omega]

theorem markY (i : Fin k) : marked B r (Y B r i) := by
  refine ⟨2*i.val+1,by omega,?_,?_⟩ <;>
    simp [origin,dest,Y,rho,show (2*i.val+1)%2 = 1 by omega,
      show (2*i.val+1+1)%2 = 0 by omega,show (2*i.val+1)/2 = i.val by omega,
      show (2*i.val+1+1)/2 = i.val+1 by omega,show (2*i.val+1+1+1)/2 = i.val+1 by omega]

theorem same_end (a b : Arc V P k) (e : dest B a = dest B b)
    (ha : hit a r) (hb : hit b r) : a = b := by
  obtain ⟨h,p,i,v⟩ := a
  obtain ⟨g,q,j,u⟩ := b
  cases h <;> cases g <;> simp [dest,hit] at e ha hb ⊢ <;> subst p <;> subst q
  · obtain ⟨t,rfl⟩ := e
    have w := congrArg (B.rank r.1) t
    rw [B.rank_eq _ _ i.isLt,B.rank_eq _ _ j.isLt] at w
    simp [Fin.ext (Nat.succ.inj w)]
  · obtain ⟨rfl,t⟩ := e
    have w := congrArg (B.rank r.2) t
    rw [B.rank_eq _ _ i.isLt,B.rank_eq _ _ j.isLt] at w
    simp [Fin.ext (Nat.succ.inj w)]

private theorem ceilExists (z : Outer V) :
    ∃ n, fixed B r z ≤ n*(radius k+2) :=
  ⟨_,Nat.le_mul_of_pos_right _ (by omega)⟩

def index (z : Outer V) := Nat.find (ceilExists B r z)

theorem index_le (z : Outer V) (n : ℕ) :
    index B r z ≤ n ↔ fixed B r z ≤ n*(radius k+2) := by
  constructor
  · intro h
    exact (Nat.find_spec (ceilExists B r z)).trans (Nat.mul_le_mul_right _ h)
  · exact Nat.find_min' (ceilExists B r z)

theorem index_rho (hk : 0 < k) (i : ℕ) (hi : i ≤ 2*k) : index B r (rho B r i) = i := by
  have h (j : ℕ) : index B r (rho B r i) ≤ j ↔ i ≤ j := by
    rw [index_le,(packed_route B r hk).rise _ hi,Nat.mul_le_mul_right_iff (by omega)]
  exact le_antisymm ((h i).mpr le_rfl) ((h _).mp le_rfl)

theorem adjacent (x y : Outer V) (h : (packed B).Adj x y) :
    index B r y ≤ index B r x + 1 := by
  have hk : 0 < k := by obtain ⟨a,_⟩ := h; exact Nat.zero_lt_of_lt a.2.2.1.isLt
  rw [index_le,Nat.succ_mul]
  exact ((packed_route B r hk).bound x y h).trans
    (Nat.add_le_add_right ((index_le B r x _).mp le_rfl) _)

/-- If a full rank increase enters the canonical path, the traversal must be
its oriented predecessor. This excludes bonuses on all other arcs. -/
theorem into (a : Arc V P k) (i : ℕ) (hi : i ≤ 2*k)
    (t : dest B a = rho B r i)
    (h : index B r (origin B a) < index B r (dest B a)) : marked B r a := by
  have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
  rw [t,index_rho B r hk i hi] at h
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  subst i
  have e := (index_le B r (origin B a) j).mp (Nat.le_of_lt_succ h)
  have ha := (advances B r a).2.2 (by
    rw [t,(packed_route B r hk).rise _ hi,Nat.succ_mul]
    omega)
  obtain ⟨b,x,y,hb⟩ := arc_step B r j hi
  rw [same_end B r a b (t.trans y.symm) ha hb]
  exact ⟨j,hi,x,y⟩

theorem reverse_into (a : Arc V P k) (i : ℕ) (hi : i ≤ 2*k)
    (t : origin B a = rho B r i) :
    index B r (origin B a) ≤ index B r (dest B a) := by
  have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
  by_contra! h
  rw [t,index_rho B r hk i hi] at h
  have d := (index_le B r (dest B a) _).mp le_rfl
  have u := (advances B r a).2.1
  rw [t,(packed_route B r hk).rise _ hi] at u
  have m := Nat.mul_le_mul_right (radius k+2) h
  rw [Nat.succ_mul] at m
  omega

/-- Exactly the consecutive edges of the designated path, never a turn
between two arcs at unrelated indices. -/
def turns : Set (Sym2 (Node V P k)) :=
  {e | ∃ a b i, traverses B r a i ∧ traverses B r b (i+1) ∧ e = s(right a,left b)}

theorem consecutive (a b : Arc V P k) (t : dest B a = origin B b)
    (u : marked B r a) (v : marked B r b) : s(right a,left b) ∈ turns B r := by
  obtain ⟨i,hi,x,y⟩ := u
  obtain ⟨j,hj,z,w⟩ := v
  have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
  have g := congrArg (index B r) (y.symm.trans (t.trans z))
  rw [index_rho B r hk _ hi,index_rho B r hk _ hj.le] at g
  subst j
  exact ⟨a,b,i,⟨hi,x,y⟩,⟨hj,z,w⟩,rfl⟩

theorem tag_of_turn (a b : Arc V P k) (h : s(right a,left b) ∈ turns B r) :
    tag a b = r := by
  obtain ⟨c,d,i,u,v,e⟩ := h
  rcases Sym2.eq_iff.mp e with ⟨x,y⟩|⟨x,_⟩
  · have ea : a = c := congrArg Prod.fst x
    have eb : b = d := congrArg Prod.fst y
    subst c
    subst d
    exact hit_tag B a b r (u.2.2.trans v.2.1.symm) (owns B r ⟨i,u⟩) (owns B r ⟨i+1,v⟩)
  · exact absurd x (apart a d)

theorem claim_three (q : P × P) (ne : r ≠ q) : Disjoint (turns B r) (turns B q) := by
  apply Set.disjoint_left.mpr
  intro e hr hq
  obtain ⟨a,b,_,_,_,rfl⟩ := id hr
  exact ne ((tag_of_turn B r a b hr).symm.trans (tag_of_turn B q a b hq))
end
end AdditiveLB.Exact
