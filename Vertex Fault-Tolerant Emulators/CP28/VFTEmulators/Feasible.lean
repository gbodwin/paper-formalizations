import VFTEmulators.Ascent
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Graph V} {x y : V}
    {S F : Finset V} {k f D : ℕ} {X : SetR V} {p : V × V} {C : V × V → ℕ}

def Arms (H : Graph V) (F : Finset V) (x y : V) (k : ℕ) (p : V × V) :=
  p.1 ≠ p.2 ∧ ∃ (b : Bool) (m n : ℕ), m+n < k ∧
    dist H unitW F p.1 (dir x y b).1 ≤ m ∧ dist H unitW F p.2 (dir x y b).2 ≤ n

open scoped Classical in
def feasible (H : Graph V) (F : Finset V) (x y : V) (k : ℕ) :=
  univ.filter (Arms H F x y k)

omit [DecidableEq V] in
theorem feasible_iff : p ∈ feasible H F x y k ↔ Arms H F x y k p := by simp [feasible]

omit [DecidableEq V] in
theorem reverse_set (H : Graph V) (F : Finset V) (x y : V) (k : ℕ) :
    feasible H F x y k = feasible H F y x k := by
  ext p
  rw [feasible_iff,feasible_iff]
  constructor <;> rintro ⟨ne,b,m,n,lt,a,c⟩ <;>
    exact ⟨ne,!b,m,n,lt,by cases b <;> exact a,by cases b <;> exact c⟩

def price (D : ℕ) (C : V × V → ℕ) : Resource V → ℕ := Sum.elim (fun _ => D) C
def marks (F : Finset V) (P : Finset (V × V)) : SetR V :=
  F.image Sum.inl ∪ P.image Sum.inr

omit [Fintype V] in
theorem marks_price (F : Finset V) (P : Finset (V × V)) (D : ℕ) (C : V × V → ℕ) :
    ∑ i ∈ marks F P, price D C i = F.card*D + ∑ p ∈ P, C p := by
  have dis : Disjoint (F.image (Sum.inl : V → Resource V)) (P.image Sum.inr) := by
    simp [disjoint_left]
  rw [marks,sum_union dis,sum_image (Function.Injective.injOn Sum.inl_injective),
    sum_image (Function.Injective.injOn Sum.inr_injective)]
  simp [price]

theorem from_hits (h : Cover.hitsAll (family H x y k) X) :
    (↑(2*k-1 : ℕ) : ℝ≥0∞) < dist H unitW (faults X x y) x y ∧
    marks (faults X x y) (feasible H (faults X x y) x y k) ⊆ X := by
  have blocked : ∀ A, Demand H x y k A → Disjoint A X → False := by
    intro A a d
    obtain ⟨z,m,n⟩ := h A (in_family.mpr a)
    exact disjoint_left.mp d m n
  constructor
  · apply lt_of_not_ge
    intro le
    obtain ⟨S,j,small,path,ok⟩ := reachable.mp le
    exact blocked _ (.plain path small) (avoids.mpr ok)
  intro i hi
  rcases mem_union.mp hi with a|a
  · obtain ⟨v,m,rfl⟩ := mem_image.mp a
    exact (mem_filter.mp m).2.2.2
  obtain ⟨p,m,rfl⟩ := mem_image.mp a
  obtain ⟨ne,b,i,j,lt,l,r⟩ := feasible_iff.mp m
  obtain ⟨S,m,le,u,d⟩ := reachable.mp l
  obtain ⟨T,n,le',v,e⟩ := reachable.mp r
  by_contra miss
  exact blocked _ (.pair (b := b) ne u v (by omega)) (clear_pair.mpr ⟨miss,d,e⟩)

theorem to_hits (hx : x ∉ F) (hy : y ∉ F)
    (far : (↑(2*k-1 : ℕ) : ℝ≥0∞) < dist H unitW F x y) :
    Cover.hitsAll (family H x y k) (marks F (feasible H F x y k)) := by
  let X := marks F (feasible H F x y k)
  have eq : faults X x y = F := by
    ext v
    simp [faults,X,marks]
    grind
  intro A a
  by_contra! away
  have d : Disjoint A X := disjoint_left.mpr away
  cases in_family.mp a with
  | plain p le =>
    have z := avoids.mp d
    rw [eq] at z
    exact far.not_ge (reachable.mpr ⟨_,_,le,p,z⟩)
  | @pair p S T m n b ne l r lt =>
    obtain ⟨miss,u,v⟩ := clear_pair.mp d
    rw [eq] at u v
    exact miss (mem_union_right _ (mem_image.mpr ⟨p,feasible_iff.mpr
      ⟨ne,b,m,n,lt,hop_realize l u,hop_realize r v⟩,rfl⟩))

def value (H : Graph V) (x y : V) (k D : ℕ) (C : V × V → ℕ) :=
  ∑ i ∈ (graphCover H x y k (price D C)).1, price D C i

theorem insert_case (ne : x ≠ y) (fresh : s(x,y) ∉ H)
    (low : value H x y k D C < 4*k*f*D) :
    ∃ F : Finset V, F.card ≤ 4*k*f ∧ x ∉ F ∧ y ∉ F ∧
      (↑(2*k-1 : ℕ) : ℝ≥0∞) < dist H unitW F x y ∧
      ∑ p ∈ feasible H F x y k, C p < 4*k*f*D := by
  let X := (graphCover H x y k (price D C)).1
  obtain ⟨far,sub⟩ := from_hits (graph_certificate ne fresh k (price D C)).2.1
  have le := (sum_le_sum_of_subset (f := price D C) sub).trans_lt low
  rw [marks_price] at le
  refine ⟨faults X x y,?_,by simp [faults],by simp [faults],far,by unfold X; omega⟩
  exact (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) le)).le

theorem skip_case (pos : 0 < k) (ne : x ≠ y) (fresh : s(x,y) ∉ H)
    (high : 4*k*f*D ≤ value H x y k D C) (bound : F.card ≤ f)
    (hx : x ∉ F) (hy : y ∉ F) (far : (↑(2*k-1 : ℕ) : ℝ≥0∞) < dist H unitW F x y) :
    f*D ≤ ∑ p ∈ feasible H F x y k, C p := by
  have h := high.trans ((graph_certificate ne fresh k (price D C)).2.2 _ (to_hits hx hy far))
  rw [marks_price] at h
  by_contra! small
  have a := Nat.mul_le_mul_right D bound
  have b := (Nat.mul_le_mul_right (F.card*D + ∑ p ∈ feasible H F x y k, C p)
    (Nat.sub_le (2*k) 1))
  have c := h.trans b
  nlinarith only [c, Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_le_of_lt a small)
    (show 0 < 2*k by omega)]

end
end VFTEmulators.Dual
