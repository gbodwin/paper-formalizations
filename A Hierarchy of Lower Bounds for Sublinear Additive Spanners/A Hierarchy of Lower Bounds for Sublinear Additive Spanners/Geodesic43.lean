import Hierarchy.HopMetric
set_option autoImplicit false
namespace Hierarchy.Hop.Weighted
variable {V : Type} {G : Weighted V} {x y z : V} {n m : ℕ} {a b : ℤ}

def Follow (G : Weighted V) (x y : V) (a : ℤ) :=
  ∃ n, G.Path x y n ∧ G.cost x y n = a

theorem Follow.join (h : G.Follow x y a) (g : G.Follow y z b) : G.Follow x z (a+b) := by
  obtain ⟨i,p,e⟩ := h
  obtain ⟨j,q,f⟩ := g
  exact ⟨i+j,.join p q,by rw [add_cost,e,f]⟩

def Unit (G : Weighted V) (x y : V) (a : ℤ) :=
  (G.edge x y ∨ G.edge y x) ∧ a = |(G.level x:ℤ)-G.level y|

theorem Unit.rev (h : G.Unit x y a) : G.Unit y x a :=
  ⟨h.1.symm,h.2.trans (abs_sub_comm ..)⟩

theorem Unit.step (h : G.Unit x y a) (H : Finset (V × V)) :
    0 < a ∧ ∃ i, G.Hops H x y i 1 ∧ G.cost x y i = a := by
  obtain ⟨p,rfl⟩ := h
  rcases p with e|e
  · have := G.up _ _ e
    rw [abs_of_neg (by omega : (G.level x:ℤ)-G.level y < 0)]
    exact ⟨by omega,0,.up e,by unfold cost; omega⟩
  · have := G.up _ _ e
    rw [abs_of_pos (by omega : 0 < (G.level x:ℤ)-G.level y)]
    exact ⟨by omega,_,.down e,by unfold cost; omega⟩

structure Line (G : Weighted V) (x y : V) (a : ℤ) where
  len : ℕ
  v : ℕ → V
  c : ℕ → ℤ
  first : v 0 = x
  last : v len = y
  zero : c 0 = 0
  total : c len = a
  step : ∀ i < len, G.Unit (v i) (v (i+1)) (c (i+1)-c i)

def Line.concat (L : G.Line x y a) (M : G.Line y z b) : G.Line x z (a+b) where
  len := L.len + M.len
  v i := if i ≤ L.len then L.v i else M.v (i - L.len)
  c i := if i ≤ L.len then L.c i else a + M.c (i - L.len)
  first := by simp [L.first]
  last := by
    split
    · have h : M.len = 0 := by omega
      rw [h,Nat.add_zero,L.last,← M.first,← h,M.last]
    · rw [Nat.add_sub_cancel_left,M.last]
  zero := by simp [L.zero]
  total := by
    split
    · have h : M.len = 0 := by omega
      have g := M.total
      rw [h,M.zero] at g
      rw [h,Nat.add_zero,L.total,← g,add_zero]
    · rw [Nat.add_sub_cancel_left,M.total]
  step i hi := by
    rcases lt_trichotomy i L.len with h|h|h
    · simpa only [ite_eq_left h.le,ite_eq_left (show i+1 ≤ L.len by omega)] using L.step i h
    · subst i
      have g := M.step 0 (by omega)
      simp only [ite_eq_left le_rfl,ite_eq_right (show ¬L.len+1 ≤ L.len by omega),
        L.last,L.total,Nat.add_sub_cancel_left,add_sub_cancel_left]
      simpa only [M.first,M.zero,sub_zero] using g
    · simp only [ite_eq_right (by omega : ¬i ≤ L.len),ite_eq_right (by omega : ¬i+1 ≤ L.len),
        add_sub_add_left_eq_sub,show i+1-L.len=i-L.len+1 by omega]
      exact M.step _ (by omega)

theorem Unit.line (e : G.Unit x y a) : Nonempty (G.Line x y a) := by
  refine ⟨⟨1,fun i => if i=0 then x else y,fun i => if i=0 then 0 else a,
    rfl,rfl,rfl,rfl,?_⟩⟩
  intro i h
  have : i=0 := by omega
  simpa [this] using e

theorem line (p : G.Path x y n) : Nonempty (G.Line x y (G.cost x y n)) := by
  induction p with
  | nil x => exact ⟨⟨0,fun _ => x,fun _ => 0,rfl,rfl,rfl,by simp [cost],by simp⟩⟩
  | @up x y e =>
    have := G.up _ _ e
    exact Unit.line ⟨Or.inl e,by rw [abs_of_neg (by omega : (G.level x:ℤ)-G.level y < 0)];unfold cost;omega⟩
  | @down x y e =>
    have := G.up _ _ e
    exact Unit.line ⟨Or.inr e,by rw [abs_of_pos (by omega : 0 < (G.level y:ℤ)-G.level x)];unfold cost;omega⟩
  | join _ _ ih jh =>
    obtain ⟨L⟩ := ih
    obtain ⟨M⟩ := jh
    rw [add_cost]
    exact ⟨L.concat M⟩

namespace Line
variable (L : G.Line x y a) {i j : ℕ}

theorem part (h : i ≤ j) (g : j ≤ L.len) :
    L.c i ≤ L.c j ∧ G.Follow (L.v i) (L.v j) (L.c j-L.c i) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,0,.nil _,by simp [cost]⟩
  | succ j _ ih =>
    obtain ⟨u,p⟩ := ih (by omega)
    obtain ⟨w,b,q,e⟩ := (L.step j g).step ∅
    refine ⟨by omega,?_⟩
    rw [show L.c (j+1)-L.c i = L.c j-L.c i+(L.c (j+1)-L.c j) by omega]
    exact p.join ⟨b,G.expand q,e⟩

theorem minimal (h : i ≤ j) (g : j ≤ L.len)
    (s : ∀ t, G.Path x y t → a ≤ G.cost x y t)
    (q : G.Follow (L.v i) (L.v j) b) : L.c j-L.c i ≤ b := by
  have p := (L.part (Nat.zero_le i) (h.trans g)).2
  have r := (L.part g le_rfl).2
  rw [L.first,L.zero] at p
  rw [L.last,L.total] at r
  obtain ⟨t,w,e⟩ := (p.join q).join r
  have := s t w
  omega

theorem simple (s : ∀ t, G.Path x y t → a ≤ G.cost x y t) (u : i < j)
    (g : j ≤ L.len) : L.v i ≠ L.v j := by
  intro e
  have h := L.minimal u.le g s (b:=0) (by rw [e]; exact ⟨0,.nil _,by simp [cost]⟩)
  have w := ((L.step i (u.trans_le g)).step ∅).1
  have := (L.part (show i+1 ≤ j by omega) g).1
  omega
end Line

theorem Follow.rev (p : G.Follow x y a) : G.Follow y x a := by
  obtain ⟨i,q,rfl⟩ := p
  induction q with
  | nil => exact ⟨0,.nil _,rfl⟩
  | up e => exact ⟨_,.down e,(G.edge_weight e).2.1.trans (G.edge_weight e).1.symm⟩
  | down e => exact ⟨0,.up e,(G.edge_weight e).1.trans (G.edge_weight e).2.1.symm⟩
  | join _ _ ih jh => rw [add_cost,add_comm];exact jh.join ih

theorem flipShortest (s : G.Shortest x y n) :
    ∃ m, G.Shortest y x m ∧ G.cost y x m = G.cost x y n := by
  obtain ⟨m,p,e⟩ := Follow.rev (G:=G) (x:=x) (y:=y) (a:=G.cost x y n) ⟨_,s.1,rfl⟩
  refine ⟨m,⟨p,fun j q => ?_⟩,e⟩
  obtain ⟨i,r,f⟩ := Follow.rev (G:=G) (x:=y) (y:=x) (a:=G.cost y x j) ⟨_,q,rfl⟩
  exact e.le.trans ((s.2 i r).trans f.le)

theorem Hops.rev {H : Finset (V × V)} (p : G.Hops H x y n m) :
    ∃ i, G.Hops H y x i m ∧ G.cost y x i = G.cost x y n := by
  induction p with
  | nil => exact ⟨0,.nil _,rfl⟩
  | up e => exact ⟨_,.down e,(G.edge_weight e).2.1.trans (G.edge_weight e).1.symm⟩
  | down e => exact ⟨0,.up e,(G.edge_weight e).1.trans (G.edge_weight e).2.1.symm⟩
  | hop e s =>
    obtain ⟨j,q,f⟩ := flipShortest s
    exact ⟨j,.hop e.symm q,f⟩
  | join _ _ ih jh =>
    obtain ⟨j,q,f⟩ := ih
    obtain ⟨i,r,g⟩ := jh
    exact ⟨i+j,by simpa only [Nat.add_comm] using Hops.join r q,by rw [add_cost,add_cost,g,f,add_comm]⟩
end Hierarchy.Hop.Weighted
