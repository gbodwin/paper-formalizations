import MLWAS.Witness
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


structure Trip (G : Graph V) where
  x : V
  y : V
  len : ℕ
  path : Walk G G.E x y len
  shortest : Short G x y len

/-- Buy a prefix as far as a marked cluster, or pay for the entire path. -/
structure Cut (H : Edges V) (M : Family V) (D : Trip G) (budget : ℕ) where
  z : V
  add : Edges V
  left : ℕ
  right : ℕ
  sub : add ⊆ G.E
  small : add.card ≤ budget
  pre : Walk G (H ∪ add) D.x z left
  rem : Walk G G.E z D.y right
  total : left + right = D.len
  stop : (z = D.y ∧ right = 0) ∨ ∃ C ∈ M, z ∈ C

variable {M : Family V} {D : Trip G} {k : ℕ}

theorem complete_cut (H : Edges V) (M : Family V) (D : Trip G)
    (tr : Trace G D.x D.y D.len F) (sub : F ⊆ G.E) :
    Nonempty (Cut H M D (F \ H).card) := by
  refine ⟨⟨D.y,F \ H,D.len,0,sdiff_subset.trans sub,le_rfl,tr.walk.mono ?_,
    .nil _,rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
  rw [union_sdiff_self_eq_union]
  exact subset_union_right

theorem affordable (H : Edges V) (M : Family V) (D : Trip G) : ∃ k, Nonempty (Cut H M D k) := by
  obtain ⟨J,hJ,tr⟩ := D.path.trace
  exact ⟨_,complete_cut H M D tr hJ⟩

def price (H : Edges V) (M : Family V) (D : Trip G) := Nat.find (affordable H M D)
def getCut (H : Edges V) (M : Family V) (D : Trip G) : Cut H M D (price H M D) :=
  Classical.choice (Nat.find_spec (affordable H M D))

theorem price_le (c : Cut H M D k) : price H M D ≤ k :=
  Nat.find_min' (affordable H M D) ⟨c⟩

theorem price_insert (H : Edges V) (M : Family V) (D : Trip G) (C : Finset V) :
    price H (insert C M) D ≤ price H M D := by
  let c := getCut H M D
  apply price_le { c with stop := ?_ }
  exact c.stop.imp_right fun ⟨B,hB,h⟩ => ⟨B,mem_insert_of_mem hB,h⟩

def useful (H : Edges V) (A M : Family V) (D : Trip G) :=
  A.filter fun C => 2 * price H (insert C M) D < price H M D

/-- First ⌈price/2⌉ missing edges give useful cluster positions. -/
theorem prefix_count (p : Ready G A H) (M : Family V) (D : Trip G)
    {F J : Edges V} {z : V} {i j : ℕ}
    (tail : Trace G z D.y j F) (inc : F ⊆ G.E) (sub : J ⊆ G.E)
    (pre : Walk G (H ∪ J) D.x z i) (eq : i+j=D.len)
    (T : Finset (Finset V × ℕ))
    (has : ∀ v ∈ useful H A M D ×ˢ range (2*G.W+1),
      i ≤ base G D.x v.1 + v.2 → v ∈ T) :
    price H M D ≤ 2*(J.card+T.card) := by
  generalize hy : D.y = y at tail
  induction tail generalizing i J T with
  | nil a =>
    have c : Cut H M D J.card :=
      ⟨a,J,i,0,sub,le_rfl,pre,by rw [hy]; exact .nil _,eq,Or.inl ⟨hy.symm,rfl⟩⟩
    have := price_le c
    omega
  | @cons a b y j F tail ih =>
    by_cases cheap : 2*J.card < price H M D
    · have ab := inc (mem_insert_self ..)
      have pos := (G.bounds _ ab).1
      have nextSub := (subset_insert _ _).trans inc
      by_cases h : s(a,b) ∈ H
      · exact ih nextSub sub (pre.append (.edge (mem_union_left _ h))) (by omega) T
          (fun v hv hv' => has v hv (by omega)) hy
      obtain ⟨C,hc,ha⟩ := p.miss a b ab h
      have suf : Walk G G.E a D.y (G.w s(a,b)+j) := by
        rw [hy]
        exact (Trace.cons tail).walk.mono inc
      have c : Cut H (insert C M) D J.card :=
        ⟨a,J,i,_,sub,le_rfl,pre,suf,eq,Or.inr ⟨C,mem_insert_self ..,ha⟩⟩
      have good : C ∈ useful H A M D :=
        mem_filter.mpr ⟨hc,lt_of_le_of_lt (Nat.mul_le_mul_left 2 (price_le c)) cheap⟩
      have r := pre.mono (union_subset p.sub sub)
      obtain ⟨l,u⟩ := offset Subset.rfl ((p.diam _ hc).mono p.sub) D.shortest ha r suf eq
      let v := (C,i-base G D.x C)
      have mem : v ∈ T := has v (mem_product.mpr ⟨good,mem_range.mpr (by dsimp [v]; omega)⟩)
        (Nat.add_sub_of_le l).ge
      have grow : H ∪ J ⊆ H ∪ insert s(a,b) J := union_subset_union_right (subset_insert ..)
      have step := ih nextSub (insert_subset ab sub)
        ((pre.mono grow).append (.edge (mem_union_right _ (mem_insert_self ..)))) (by omega)
        (T.erase v) (by
          intro w hw hpos
          refine mem_erase.mpr ⟨?_,has w hw (by omega)⟩
          intro he
          rw [he] at hpos
          dsimp [v] at hpos
          omega) hy
      rw [card_erase_of_mem mem] at step
      have := card_insert_le s(a,b) J
      have := card_pos.mpr ⟨_,mem⟩
      omega
    · omega

theorem price_sq (p : Ready G A H) (M : Family V) (D : Trip G) :
    price H M D ^ 2 ≤ 4*(2*G.W+1) *
      ∑ C ∈ A, (price H M D - price H (insert C M) D) := by
  obtain ⟨J,hJ,tr⟩ := D.path.trace
  have ct := prefix_count p M D tr hJ (empty_subset _) (.nil _) (by simp)
    (useful H A M D ×ˢ range (2*G.W+1)) (fun _ hv _ => hv)
  rw [card_empty,zero_add,card_product,card_range] at ct
  let f := fun C => price H M D - price H (insert C M) D
  have db : (useful H A M D).card * price H M D ≤ 2 * ∑ C ∈ A, f C := by
    have h : ∑ _ ∈ useful H A M D, price H M D ≤ ∑ C ∈ useful H A M D, 2*f C := by
      apply sum_le_sum
      intro C hC
      have := (mem_filter.mp hC).2
      dsimp [f]
      omega
    rw [sum_const,smul_eq_mul,← mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) (fun _ _ _ => Nat.zero_le _)))
  calc
    _ ≤ 2*((useful H A M D).card*(2*G.W+1))*price H M D := by rw [sq]; exact Nat.mul_le_mul_right _ ct
    _ = 2*(2*G.W+1)*((useful H A M D).card*price H M D) := by ring
    _ ≤ 2*(2*G.W+1)*(2*∑ C ∈ A, f C) := Nat.mul_le_mul_left _ db
    _ = _ := by unfold f; ring

end
end MLWAS
