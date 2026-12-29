import OptimalInner.Bands
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite coordinate model and the paths needed before pruning on
pages 35–38. Distances between grid points are bounded by taxicab length. -/
namespace OptimalInner.Core

variable {m f : ℕ}

def embed (p : Box m f) : Pt := (p.1.val,p.2.val)

theorem inside_box (p : Box m f) : Grid m f (embed p) := by
  have hx := p.1.isLt
  have hy := p.2.isLt
  unfold Grid embed
  dsimp only
  exact ⟨by omega,by exact_mod_cast hx,by omega,by exact_mod_cast hy⟩

def boxEquiv (m f : ℕ) : Box m f ≃ {p : Pt // Grid m f p} where
  toFun p := ⟨embed p,inside_box p⟩
  invFun p := by
    have h := p.property
    unfold Grid at h
    refine (⟨p.val.1.toNat,?_⟩,⟨p.val.2.toNat,?_⟩)
    · exact_mod_cast (show (p.val.1.toNat : ℤ) < 100*m*f by omega)
    · exact_mod_cast (show (p.val.2.toNat : ℤ) < 1600*m^2*f by omega)
  left_inv p := by simp [embed]
  right_inv p := by
    obtain ⟨hx,-,hy,-⟩ := p.property
    exact Subtype.ext (Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy))

def taxicab (p q : Pt) := (p.1-q.1).natAbs + (p.2-q.2).natAbs

variable {M F : ℤ} {p q : Pt}

theorem closer (hp : Grid M F p) (hq : Grid M F q) (hne : p ≠ q) :
    ∃ u, Unit p u ∧ Grid M F u ∧ taxicab u q + 1 = taxicab p q := by
  obtain ⟨hx,hx',hy,hy'⟩ := hp
  obtain ⟨ha,ha',hb,hb'⟩ := hq
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact ⟨_,Or.inl rfl,by unfold Grid; dsimp; omega,by unfold taxicab; dsimp; omega⟩
  · rcases lt_trichotomy p.2 q.2 with e | e | e
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),by unfold Grid; dsimp; omega,
        by unfold taxicab; dsimp; omega⟩
    · exact (hne (Prod.ext h e)).elim
    · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),by unfold Grid; dsimp; omega,
        by unfold taxicab; dsimp; omega⟩
  · exact ⟨_,Or.inr (Or.inl rfl),by unfold Grid; dsimp; omega,by unfold taxicab; dsimp; omega⟩

theorem grid_path {p : Pt} (hp : Grid M F p) (hq : Grid M F q) :
    ∃ π : ℕ → Pt, π 0 = p ∧ π (taxicab p q) = q ∧
      Walk M π (taxicab p q) ∧ ∀ i ≤ taxicab p q, Grid M F (π i) := by
  by_cases e : p = q
  · subst q
    exact ⟨fun _ => p,rfl,rfl,fun _ h => by simp [taxicab] at h,fun _ _ => hp⟩
  obtain ⟨u,hu,gu,len⟩ := closer hp hq e
  obtain ⟨π,start,stop,walk,hπ⟩ := grid_path gu hq
  rw [← len]
  refine ⟨fun i => Nat.casesOn i p π,rfl,stop,?_,?_⟩
  · rintro (_|i) hi
    · exact Or.inl (show Unit p (π 0) by rw [start]; exact hu)
    · exact walk i (by omega)
  · rintro (_|i) hi
    · exact hp
    · exact hπ i (by omega)
termination_by taxicab p q
decreasing_by omega

theorem diameter (hp : Grid M F p) (hq : Grid M F q) :
    (taxicab p q : ℤ) ≤ 100*M*F + 1600*M^2*F := by
  unfold Grid at hp hq
  unfold taxicab
  omega

end OptimalInner.Core

/-! A.5. Enumerate all unit steps by the child. The triple (i,l,j)
is on the link from node l of height i above the leaves, j units
toward its parent. The parent endpoint belongs to the next level.
At scale S the length of that link is 2^(i+1) S. -/
namespace OptimalInner.Tree

abbrev Node := ℕ × ℕ × ℕ
def root (d : ℕ) : Node := (d,0,0)
def leaf (l : ℕ) : Node := (0,l,0)
def span (i S : ℕ) := 2^i*(2*S)
def up (S : ℕ) (p : Node) : Node :=
  if p.2.2+1 = span p.1 S then (p.1+1,p.2.1/2,0) else (p.1,p.2.1,p.2.2+1)

def layer (d S i : ℕ) : Finset Node :=
  {i} ×ˢ (Finset.range (2^(d-i)) ×ˢ Finset.range (span i S))

def children (d S : ℕ) := (Finset.range d).biUnion (layer d S)
def nodes (d S : ℕ) := insert (root d) (children d S)
def height (S : ℕ) (p : Node) := span p.1 S - 2*S + p.2.2
def x (S : ℕ) (p : Node) : ℤ :=
  (span p.1 S : ℤ)*p.2.1 - (p.2.1%2 : ℕ)*p.2.2

variable {d S i l j : ℕ} {p q : Node}

theorem mem_children : (i,l,j) ∈ children d S ↔
    i < d ∧ l < 2^(d-i) ∧ j < span i S := by
  simp [children, layer, Finset.mem_product, eq_comm]

theorem layer_size (hi : i < d) :
    (layer d S i).card = 2^d*(2*S) := by
  rw [layer,Finset.card_product,Finset.card_singleton,one_mul,
    Finset.card_product,Finset.card_range,Finset.card_range,span,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel hi.le]

theorem child_count (d S : ℕ) : (children d S).card = d*(2^d*(2*S)) := by
  have h : (Finset.range d : Set ℕ).PairwiseDisjoint (layer d S) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp h₁).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1))
  rw [children,Finset.card_biUnion h]
  calc
    _ = ∑ _i ∈ Finset.range d, 2^d*(2*S) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact layer_size (Finset.mem_range.mp hi)
    _ = _ := by simp

theorem node_count (d S : ℕ) : (nodes d S).card = d*(2^d*(2*S)) + 1 := by
  have h : root d ∉ children d S := by simp [root,mem_children]
  rw [nodes,Finset.card_insert_of_notMem h,child_count]

theorem span_pos (i : ℕ) (hs : 0 < S) : 0 < span i S :=
  Nat.mul_pos (pow_pos (by decide) _) (by omega)

theorem span_min (i S : ℕ) : 2*S ≤ span i S := by
  have h : 0 < 2^i := pow_pos (by decide) _
  exact Nat.le_mul_of_pos_left _ h

theorem up_mem (hs : 0 < S) (hp : p ∈ children d S) : up S p ∈ nodes d S := by
  obtain ⟨i,l,j⟩ := p
  obtain ⟨hi,hl,hj⟩ := mem_children.mp hp
  rw [nodes, Finset.mem_insert,up]
  dsimp
  split
  · have e : d-i = d-(i+1)+1 := by omega
    rw [e,pow_succ] at hl
    by_cases last : i+1=d
    · left
      rw [last,Nat.sub_self,pow_zero] at hl
      rw [last,show l/2 = 0 by omega]
      rfl
    · exact Or.inr (mem_children.mpr ⟨by omega,by omega,span_pos _ hs⟩)
  · exact Or.inr (mem_children.mpr ⟨hi,hl,by omega⟩)

theorem height_up (p : Node) (S : ℕ) : height S (up S p) = height S p + 1 := by
  have h := span_min p.1 S
  have e : span (p.1+1) S = 2*span p.1 S := by unfold span; rw [pow_succ]; ring
  rw [up]
  split <;> simp only [height,e] <;> omega

theorem x_up (p : Node) (S : ℕ) :
    x S (up S p) ≤ x S p ∧ x S p ≤ x S (up S p)+1 := by
  have e : span (p.1+1) S = 2*span p.1 S := by unfold span; rw [pow_succ]; ring
  have ht : (p.2.1 : ℤ) = 2*(↑(p.2.1/2) : ℤ)+↑(p.2.1%2) := by omega
  have hh := congrArg (fun z : ℤ => (span p.1 S : ℤ)*z) ht
  have hm : (↑(p.2.1%2) : ℤ) ≤ 1 := by omega
  have hn := Int.natCast_nonneg (p.2.1%2)
  rw [up]
  split
  · next he =>
    have h := congrArg (fun z : ℕ => (↑(p.2.1%2) : ℤ)*z) he
    simp only [x,e,Nat.cast_mul,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h ⊢
    constructor <;> linarith only [h,hh,hm,hn]
  · simp only [x,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [hm,hn]

end OptimalInner.Tree

namespace OptimalInner.Tree

def Adj (d S : ℕ) (p q : Node) :=
  (p ∈ children d S ∧ up S p = q) ∨ (q ∈ children d S ∧ up S q = p)
def Walk (d S : ℕ) (π : ℕ → Node) (n : ℕ) := ∀ i < n, Adj d S (π i) (π (i+1))
def climb (S : ℕ) (p : Node) : ℕ → Node
  | 0 => p
  | i+1 => up S (climb S p i)
def depth (d S : ℕ) := height S (root d)

variable {d S n l l' : ℕ} {p q : Node} {π : ℕ → Node}

theorem depth_eq (d S : ℕ) : depth d S + 2*S = 2^d*(2*S) := by
  exact Nat.sub_add_cancel (span_min d S)

theorem height_lt (hp : p ∈ children d S) : height S p < depth d S := by
  obtain ⟨i,l,j⟩ := p
  obtain ⟨hi,-,hj⟩ := mem_children.mp hp
  have h₁ := span_min i S
  have h₂ : 2*span i S ≤ 2^d*(2*S) := by
    calc
      _ = 2^(i+1)*(2*S) := by unfold span; rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  have := depth_eq d S
  simp only [height]
  omega

theorem leaf_mem (hs : 0 < S) (hl : l < 2^d) : leaf l ∈ nodes d S := by
  rw [nodes,Finset.mem_insert,leaf]
  by_cases hd : d = 0
  · subst d
    simp only [pow_zero] at hl
    left
    rw [show l = 0 by omega]
    rfl
  · right
    exact mem_children.mpr ⟨by omega,by simpa using hl,span_pos _ hs⟩

theorem climb_height (S : ℕ) (p : Node) (i : ℕ) :
    height S (climb S p i) = height S p + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [climb,height_up,ih,Nat.add_assoc]

theorem root_path (hs : 0 < S) (hl : l < 2^d) :
    Walk d S (climb S (leaf l)) (depth d S) ∧
    climb S (leaf l) (depth d S) = root d := by
  have hh (i : ℕ) : height S (climb S (leaf l) i) = i := by
    rw [climb_height]
    simp [leaf,height,span]
  have child (i : ℕ) (hi : i < depth d S) (hm : climb S (leaf l) i ∈ nodes d S) :
      climb S (leaf l) i ∈ children d S := by
    rcases Finset.mem_insert.mp hm with h | h
    · have := hh i
      rw [h] at this
      exact (hi.ne this.symm).elim
    · exact h
  have mem (i : ℕ) (hi : i ≤ depth d S) : climb S (leaf l) i ∈ nodes d S := by
    induction i with
    | zero => exact leaf_mem hs hl
    | succ i ih => exact up_mem hs (child _ hi (ih (by omega)))
  constructor
  · exact fun i hi => Or.inl ⟨child i hi (mem i hi.le),rfl⟩
  · rcases Finset.mem_insert.mp (mem _ le_rfl) with h | h
    · exact h
    · exact ((height_lt h).ne (hh _)).elim

theorem step_height (h : Adj d S p q) :
    height S q ≤ height S p + 1 ∧
    (height S q = height S p + 1 → q = up S p) := by
  rcases h with ⟨-,rfl⟩ | ⟨-,rfl⟩
  · simp [height_up]
  · rw [height_up]; omega

theorem rigidity (w : Walk d S π n) :
    height S (π n) < height S (π 0)+n ∨
      ∀ i ≤ n, π i = climb S (π 0) i := by
  induction n with
  | zero =>
    right
    intro i hi
    rw [show i = 0 by omega]
    rfl
  | succ n ih =>
    obtain ⟨bound,eq⟩ := step_height (w n (by omega))
    rcases ih (fun i hi => w i (by omega)) with h | h
    · left; omega
    have hn := congrArg (height S) (h n le_rfl)
    rw [climb_height] at hn
    by_cases e : height S (π (n+1)) = height S (π n)+1
    · right
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · rw [eq e, h n le_rfl,climb]
      · exact h i (by omega)
    · left; omega

theorem unique (w : Walk d S π n) (start : π 0 = leaf l) (stop : π n = root d)
    (len : n ≤ depth d S) :
    n = depth d S ∧ ∀ i ≤ n, π i = climb S (leaf l) i := by
  have hh : height S (π 0) = 0 := by simp [start,leaf,height,span]
  have ht : height S (π n) = depth d S := by rw [stop]; rfl
  rcases rigidity w with h | h
  · omega
  have hn := congrArg (height S) (h n le_rfl)
  rw [climb_height] at hn
  rw [start] at h
  exact ⟨by omega,h⟩

theorem x_bound (w : Walk d S π n) :
    x S (π n) ≤ x S (π 0)+n ∧ x S (π 0) ≤ x S (π n)+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => w i (by omega))
    rcases w n (by omega) with ⟨-,e⟩ | ⟨-,e⟩
    · have := x_up (π n) S
      rw [e] at this
      omega
    · have := x_up (π (n+1)) S
      rw [e] at this
      omega

theorem separated (w : Walk d S π n) (start : π 0 = leaf l) (stop : π n = leaf l') :
    (2*S : ℕ)*(l-l') ≤ n ∧ (2*S : ℕ)*(l'-l) ≤ n := by
  have h := x_bound w
  rw [start,stop] at h
  simp only [x,leaf,span,pow_zero,one_mul,Nat.cast_zero,mul_zero,sub_zero] at h
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

end OptimalInner.Tree
