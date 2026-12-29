import DynamicSpanners.Buffered.Queue
import DynamicSpanners.Locality

namespace DynamicSpanners.Buffered
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- High degree vertices use the small palette H. All others use L. -/
def palette (W : ℕ) (H L : Finset V) (g : Graph V) (v : V) :=
  if W < (nbr g v).card then H else L

def color (W : ℕ) (H L : Finset V) (g : Graph V) (v : V) :=
  centers g (palette W H L g v) v

def bucket (W : ℕ) (H L : Finset V) (g : Graph V) (p : V × V) :=
  g.filter fun e => p.1 ∈ color W H L g e.1 ∧ p.2 ∈ color W H L g e.2

def pairs (W : ℕ) (H L : Finset V) (g : Graph V) :=
  ((H ∪ L) ×ˢ (H ∪ L)).biUnion fun p => pick (bucket W H L g p)

def shared (W d : ℕ) (H L : Finset V) (g : Graph V) :=
  rows (color W H L g) ∪ pairs W H L g ∪ B d g

variable {W d : ℕ} {H L : Finset V} {g : Graph V} {v c : V}

theorem color_spec (h : c ∈ color W H L g v) :
    Adj g v c ∧ c ∈ H ∪ L := by
  obtain ⟨a,b⟩ := center_spec h
  unfold palette at b
  exact ⟨a,mem_union.mpr (by split at b <;> tauto)⟩

theorem assigned (hh : Hits g H W) (ll : Hits g L d) (big : d < (nbr g v).card) :
    (color W H L g v).Nonempty := by
  rw [color,centers,← card_pos,first_size]
  refine lt_min (by decide) (card_pos.mpr ?_)
  unfold palette
  split
  · exact hh _ ‹_›
  · exact ll _ big

theorem shared_size (W d : ℕ) (H L : Finset V) (g : Graph V) :
    (shared W d H L g).card ≤ Fintype.card V + (H.card + L.card)^2 + Fintype.card V*d := by
  have a : (rows (color W H L g)).card ≤ Fintype.card V := by
    simpa using rows_size (f := color W H L g) (d := 1) (fun _ => centers_size ..)
  have b : (pairs W H L g).card ≤ (H.card + L.card)^2 := by
    unfold pairs
    apply (unionBound _ _ 1 fun _ _ => pick_one _).trans
    rw [Nat.mul_one,card_product,Nat.pow_two]
    exact Nat.mul_le_mul (card_union_le ..) (card_union_le ..)
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add a b)) (B_size ..))

theorem shared_sub (W d : ℕ) (H L : Finset V) (g : Graph V) :
    Sub (shared W d H L g) g := by
  refine sub_union (sub_union ?_ (Sub.of_subset ?_)) (B_sub ..)
  · intro u v a
    rcases a with a | a
    · exact (color_spec (mem_rows.mp a)).1
    · exact (color_spec (mem_rows.mp a)).1.rev
  · exact biUnion_subset.mpr fun p _ => (pick_sub _).trans (filter_subset ..)

theorem shared_covers (hh : Hits g H W) (ll : Hits g L d) :
    Covers 5 g (shared W d H L g) := by
  let A := shared W d H L g
  have spoke {u i} (a : i ∈ color W H L g u) : Adj A u i :=
    .inl (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_rows.mpr a)))))
  have arc {u v} (e : (u,v) ∈ g) : Within A 5 u v := by
    by_cases z : Adj (B d g) u v
    · exact ⟨1,by decide,.step (Sub.of_subset (subset_union_right (s₁ := rows (color W H L g) ∪ pairs W H L g)) z) (.nil _)⟩
    obtain ⟨i,hi⟩ := assigned hh ll (omitted (.inl e) z)
    obtain ⟨j,hj⟩ := assigned hh ll (omitted (.inr e) (fun a => z a.rev))
    have a : (bucket W H L g (i,j)).Nonempty :=
      ⟨(u,v),mem_filter.mpr ⟨e,hi,hj⟩⟩
    obtain ⟨⟨x,y⟩,r⟩ := picked a
    obtain ⟨_,hx,hy⟩ := mem_filter.mp (pick_sub _ r)
    have b : Adj A x y := .inl (mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨(color_spec hi).2,(color_spec hj).2⟩,r⟩)))))
    exact ⟨5,le_rfl,.step (spoke hi) (.step (spoke hx).rev
      (.step b (.step (spoke hy) (.step (spoke hj).rev (.nil _)))))⟩
  intro u v e
  exact e.elim arc fun h => (arc h).rev

def result (W d x : ℕ) (xs : List V) (g : Graph V) :=
  shared W d (seed x xs W) (seed x xs d) g

theorem shared_reliable (W d x : ℕ) (g : Graph V) :
    Reliable V x (Fintype.card V + Fintype.card V) (fun xs => Covers 5 g (result W d x xs g)) :=
  ((reliable_graph g x W).both (reliable_graph g x d)).weaken fun _ h => shared_covers h.1 h.2

end DynamicSpanners.Buffered
