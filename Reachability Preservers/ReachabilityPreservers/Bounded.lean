import ReachabilityPreservers.Joint
namespace ReachabilityPreservers.Bounded
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G H P : Graph V}

/-- Enumerate words of length g over the edges plus a skip symbol.
Only the search with constant g has polynomial candidate count. -/
def edges (G : Graph V) := (Search.order V).filter fun e => decide (e ∈ G)

def candidates (G : Graph V) : ℕ → List (Graph V)
  | 0 => [∅]
  | g+1 =>
    let L := candidates G g
    L ++ (edges G).flatMap fun e => L.map (insert e)

theorem edge_count (G : Graph V) : (edges G).length ≤ Fintype.card V ^ 2 :=
  List.length_filter_le _ _ |>.trans Search.order_size.le

theorem count (G : Graph V) (g : ℕ) :
    (candidates G g).length = ((edges G).length + 1)^g := by
  induction g with
  | zero => simp [candidates]
  | succ g ih =>
    simp [candidates,List.length_flatMap,ih,pow_succ]
    ring

theorem candidate_bound (G : Graph V) (g : ℕ) :
    (candidates G g).length ≤ (Fintype.card V^2+1)^g := by
  rw [count]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (edge_count _) _) _

theorem member (sub : H ⊆ G) (g : ℕ) (h : H.card ≤ g) : H ∈ candidates G g := by
  induction g generalizing H with
  | zero =>
    rw [card_eq_zero.mp (by omega : H.card = 0)]
    simp [candidates]
  | succ g ih =>
    rw [candidates,List.mem_append]
    by_cases l : H.card ≤ g
    · exact .inl (ih sub l)
    obtain ⟨e,m⟩ := card_pos.mp (by omega : 0 < H.card)
    have z := card_erase_add_one m
    have u : e ∈ Search.order V :=
      List.mem_flatMap.mpr ⟨e.1,by simp,List.mem_map.mpr ⟨e.2,by simp,rfl⟩⟩
    exact .inr (List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨u,decide_eq_true (sub m)⟩,
      List.mem_map.mpr ⟨H.erase e,ih ((erase_subset _ _).trans sub) (by omega),insert_erase m⟩⟩)

def best (G P : Graph V) (L : List (Graph V)) :=
  L.foldr (Search.pick G P) G

theorem best_spec (G P : Graph V) (L : List (Graph V)) :
    Preserves G (best G P L) P ∧ ∀ H ∈ L, Preserves G H P → (best G P L).card ≤ H.card := by
  induction L with
  | nil => exact ⟨⟨by rfl,fun _ _ => id⟩,by simp⟩
  | cons X L ih =>
    have h : best G P (X::L) = Search.pick G P X (best G P L) := rfl
    rw [h]
    obtain ⟨s,t⟩ := Search.pick_spec G P X (best G P L) _ (.inr ⟨ih.1,le_rfl⟩)
    refine ⟨s,fun J m v => ?_⟩
    rcases List.mem_cons.mp m with rfl|u
    · exact (Search.pick_spec G P J (best G P L) J.card (.inl ⟨v,le_rfl⟩)).2
    exact t.trans (ih.2 J u v)

def cutoff (n : ℕ) (pos : 0 < n) :=
  ((range (n+1)).filter fun i => i^7 < n^5).max' (by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    simpa using (Nat.pow_pos pos : 0 < n^5))

theorem cutoff_spec {n : ℕ} (pos : 0 < n) :
    (cutoff n pos)^7 < n^5 ∧ ∀ i : ℕ, i^7 < n^5 → i ≤ cutoff n pos := by
  have h : cutoff n pos ∈ ((range (n+1)).filter fun i => i^7 < n^5) := max'_mem _ _
  refine ⟨(mem_filter.mp h).2,fun i l => ?_⟩
  have t : i ≤ n := by
    by_contra! r
    exact l.not_ge ((Nat.pow_le_pow_right pos (by decide : 5 ≤ 7)).trans (Nat.pow_le_pow_left r.le _))
  exact le_max' ((range (n+1)).filter fun i => i^7 < n^5) i
    (mem_filter.mpr ⟨mem_range.mpr (by omega),l⟩)

variable [Nonempty V]
def solve (G P : Graph V) (c g : ℕ) :=
  Joint.law G P c {best G P (candidates G g)}

open scoped Classical

theorem ratio (opt : SteinerOptimal G P H) (c g d : ℕ) (hd : 0 < d)
    (range : H.card^7 < Fintype.card V^5 → H.card ≤ g) :
    let n := Fintype.card V
    let Y := solve G P c g
    0 < Y.card ∧ (∀ J ∈ Y, Preserves G J P) ∧
    n^c * (Y.filter fun J =>
      coefficient d (Joint.excess 1 d c) * n^(4*d+7) * H.card^(7*d) < J.card^(7*d)).card ≤ Y.card := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  refine Joint.ratio (C := 1) hd (by simpa using (show 1 ≤ Fintype.card V from hn)) opt c _ (by simp) ?_
  intro small
  let B := best G P (candidates G g)
  obtain ⟨h,t⟩ := best_spec G P (candidates G g)
  have low : B.card ≤ 1*Search.tuning (Fintype.card V)*H.card := by
    apply (t H (member opt.1.1 g (range small)) opt.1).trans
    rw [one_mul]
    exact Nat.le_mul_of_pos_left _ (Search.tune hn).1
  have eq : Joint.losses G P {B} (1*Search.tuning (Fintype.card V)*H.card) = 0 := by
    apply Multiset.card_eq_zero.mpr
    apply Multiset.filter_eq_nil.mpr
    intro J m
    rw [Multiset.mem_singleton.mp m]
    exact fun z => z ⟨h,low⟩
  rw [eq,mul_zero]
  exact Nat.zero_le _

theorem unconditional (opt : SteinerOptimal G P H) (c d : ℕ) (hd : 0 < d) :
    let n := Fintype.card V
    let Y := solve G P c (cutoff n Fintype.card_pos)
    0 < Y.card ∧ (∀ J ∈ Y, Preserves G J P) ∧
    n^c * (Y.filter fun J =>
      coefficient d (Joint.excess 1 d c) * n^(4*d+7) * H.card^(7*d) < J.card^(7*d)).card ≤ Y.card :=
  ratio opt c _ d hd ((cutoff_spec Fintype.card_pos).2 _)

end ReachabilityPreservers.Bounded
