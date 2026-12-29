import DynamicSpanners.Threshold
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace DynamicSpanners.Regroup
open Finset

variable {V : Type*} [LinearOrder V]
abbrev Block (V : Type*) := V × Finset V
abbrev Book (V : Type*) := Finset (Block V)

def Describes (G : Graph V) (F : Book V) :=
  ∀ u v, Adj G u v ↔ ∃ X, (u,X) ∈ F ∧ v ∈ X

def Hit (d : ℕ) (F : Book V) (S : Finset V) :=
  ∀ r ∈ F, d < r.2.card → (r.2 ∩ S).Nonempty

def addr (u : V) (X : Finset V) : Graph V := X.image (u, ·)
def lamp (S X : Finset V) := first 1 (X ∩ S)
def residual (d : ℕ) (F : Book V) := F.biUnion fun r => addr r.1 (first d r.2)
def spokes (S : Finset V) (F : Book V) := F.biUnion fun r => addr r.1 (lamp S r.2)
def label (F : Book V) (S : Finset V) (u v c : V) :=
  ∃ X, (u,X) ∈ F ∧ v ∈ X ∧ c ∈ lamp S X
noncomputable instance (F : Book V) (S : Finset V) (u v c : V) : Decidable (label F S u v c) :=
  Classical.propDecidable _

noncomputable def bucket (G : Graph V) (F : Book V) (S : Finset V) (p : V × V) :=
  G.filter fun e => label F S e.1 e.2 p.1 ∧ label F S e.2 e.1 p.2
noncomputable def emit (G : Graph V) (F : Book V) (S : Finset V) :=
  spokes S F ∪ (S ×ˢ S).biUnion fun p => pick (bucket G F S p)

variable {G : Graph V} {F : Book V} {S : Finset V} {d : ℕ} {u v c : V}

theorem size (G : Graph V) (F : Book V) (S : Finset V) :
    (emit G F S).card ≤ F.card + S.card^2 := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · simpa only [spokes,Nat.mul_one] using (unionBound F (fun r => addr r.1 (lamp S r.2)) 1
      fun r _ => card_image_le.trans (by rw [lamp,first_size]; exact min_le_left ..))
  · simpa only [card_product,Nat.mul_one,Nat.pow_two] using
      (unionBound (S ×ˢ S) (fun p => pick (bucket G F S p)) 1 fun _ _ => pick_one _)

theorem mass (d : ℕ) (F : Book V) : (residual d F).card ≤ F.card*d :=
  unionBound _ _ _ fun _ _ => card_image_le.trans (by rw [first_size]; exact min_le_left ..)

theorem contained (h : Describes G F) (S : Finset V) (d : ℕ) :
    Sub (emit G F S) G ∧ Sub (residual d F) G := by
  have sat (f : Finset V → Finset V) (sub : ∀ X, f X ⊆ X) :
      Sub (F.biUnion fun r => addr r.1 (f r.2)) G := by
    have one {x y : V} (a : (x,y) ∈ F.biUnion fun r => addr r.1 (f r.2)) : Adj G x y := by
      obtain ⟨⟨w,X⟩,m,b⟩ := mem_biUnion.mp a
      obtain ⟨z,n,e⟩ := mem_image.mp b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (h _ _).mpr ⟨X,m,sub X n⟩
    intro x y a
    exact a.elim one fun b => (one b).rev
  refine ⟨sub_union (sat (lamp S) fun X => (first_sub ..).trans inter_subset_left) ?_,
    sat (first d) (first_sub d)⟩
  apply Sub.of_subset
  exact biUnion_subset.mpr fun p _ => (pick_sub _).trans (filter_subset ..)

theorem colored (h : Describes G F) (ok : Hit d F S) (e : Adj G u v)
    (m : ¬ Adj (residual d F) u v) : ∃ c, label F S u v c := by
  obtain ⟨X,a,b⟩ := (h _ _).mp e
  have gt : d < X.card := by
    by_contra! le
    exact m (.inl (mem_biUnion.mpr ⟨(u,X),a,mem_image.mpr ⟨v,by rw [first_all le]; exact b,rfl⟩⟩))
  have hit := ok _ a gt
  have n : (lamp S X).Nonempty := by
    rw [← card_pos,lamp,first_size]
    exact lt_min (by decide) (card_pos.mpr hit)
  obtain ⟨c,z⟩ := n
  exact ⟨c,X,a,b,z⟩

theorem port (G : Graph V) (m : label F S u v c) : c ∈ S ∧ Adj (emit G F S) u c := by
  obtain ⟨X,a,_,b⟩ := m
  exact ⟨(mem_inter.mp (first_sub _ _ b)).2,.inl (mem_union.mpr (.inl
    (mem_biUnion.mpr ⟨(u,X),a,mem_image.mpr ⟨c,b,rfl⟩⟩)))⟩

theorem cover (h : Describes G F) (ok : Hit d F S) :
    ∀ ⦃u v⦄, Adj G u v → Adj (residual d F) u v ∨ Within (emit G F S) 5 u v := by
  have one {x y : V} (e : (x,y) ∈ G) (m : ¬ Adj (residual d F) x y) :
      Within (emit G F S) 5 x y := by
    obtain ⟨i,a⟩ := colored h ok (.inl e) m
    obtain ⟨j,b⟩ := colored h ok (.inr e) (fun w => m w.rev)
    obtain ⟨⟨r,t⟩,w⟩ := picked (show (bucket G F S (i,j)).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨e,a,b⟩⟩)
    obtain ⟨l,k⟩ := (mem_filter.mp (pick_sub _ w)).2
    have br : Adj (emit G F S) r t := .inl (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨(port G a).1,(port G b).1⟩,w⟩)))
    exact ⟨5,le_rfl,.step (port G a).2 (.step (port G l).2.rev
      (.step br (.step (port G k).2 (.step (port G b).2.rev (.nil _)))))⟩
  intro x y e
  by_cases m : Adj (residual d F) x y
  · exact .inl m
  · exact .inr (e.elim (fun w => one w m) fun w => (one w fun a => m a.rev).rev)

end DynamicSpanners.Regroup
