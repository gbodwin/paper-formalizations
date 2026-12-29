import DegreeRows
import Restore
namespace DynamicSpanners.Density
open Finset Restore Regroup.Link
variable {V : Type*} [LinearOrder V] [Fintype V]

omit [Fintype V] in
theorem reverse_step {G H : Graph V} (s : G⊆H) (l : (H \ G).card ≤ 1) :
    rev G ⊆ rev H ∧ (rev H \ rev G).card ≤ 1 := by
  have b : rev H \ rev G ⊆ (H \ G).image Prod.swap := by
    rintro ⟨u,v⟩ m
    simp only [mem_sdiff,rev_eq] at m
    exact mem_image.mpr ⟨(v,u),mem_sdiff.mpr m,rfl⟩
  exact ⟨image_mono Prod.swap s,(card_le_card b).trans (card_image_le.trans l)⟩

theorem add_one {G H : Graph V} (s : G⊆H) (l : (H \ G).card ≤ 1) (k : ℕ) :
    edits (cut k G) (cut k H) ≤ 2 := by
  by_cases h : (H \ G).Nonempty
  · obtain ⟨⟨x,y⟩,a⟩ := h
    have e : H = insert (x,y) G := by
      refine Subset.antisymm (fun f m => ?_) (insert_subset (mem_sdiff.mp a).1 s)
      by_cases n : f ∈ G
      · exact mem_insert_of_mem n
      exact mem_insert.mpr (.inl (card_le_one.mp l f (mem_sdiff.mpr ⟨m,n⟩) _ a))
    rw [e];exact (insert_bounds G k x y).1
  · have eq := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)) s
    simp [eq,edits]

omit [Fintype V] in
theorem join (G H A B : Graph V) :
    edits (G ∪ A) (H ∪ B) ≤ edits G H + edits A B := by
  have t (X Y U W : Graph V) : ((X ∪ U) \ (Y ∪ W)).card ≤ (X \ Y).card + (U \ W).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro e; simp only [mem_sdiff,mem_union];grind
  unfold edits
  have := t G H A B
  have := t H G B A
  omega

theorem pay_step (G : Graph V) (k : ℕ) (e : V × V) :
    edits (reserve k G) (reserve k (flip G e)) ≤ 4 ∧ edits (extra k G) (extra k (flip G e)) ≤ 1 := by
  have aux (X : Graph V) :
      edits (reserve k X) (reserve k (insert e X)) ≤ 4 ∧
      edits (extra k X) (extra k (insert e X)) ≤ 1 := by
    obtain ⟨p,h,l⟩ := insert_bounds X k e.1 e.2
    obtain ⟨b,w⟩ := reverse_step h l
    refine ⟨(join ..).trans (Nat.add_le_add p (add_one b w k)),?_⟩
    rw [edits,sdiff_eq_empty_iff_subset.mpr h,card_empty,Nat.zero_add]
    exact l
  unfold Regroup.Link.flip
  split
  next m =>
    rw [edits_comm,edits_comm (extra k G)]
    simpa only [insert_erase m] using aux (G.erase e)
  · exact aux G

theorem reserve_ok {G : Graph V} (k : ℕ) (h : Single G) :
    Single (reserve k G) ∧ Sub (reserve k G) G ∧ Degree (reserve k G) (2*k) := by
  have a {x y : V} (e : (x,y) ∈ reserve k G) :
      (x,y) ∈ cut k G ∨ (y,x) ∈ extra k G :=
    (mem_union.mp e).imp_right fun m => rev_eq.mp (included _ _ m)
  have one {x y : V} (e : (x,y) ∈ reserve k G) : Adj G x y :=
    (a e).imp (fun m => included _ _ m) (fun m => (mem_sdiff.mp m).1)
  refine ⟨?_,fun _ _ m => m.elim one fun e => (one e).rev,?_⟩
  · intro x y e f
    rcases a e with m|m <;> rcases a f with n|n
    · exact h (included _ _ m) (included _ _ n)
    · exact (mem_sdiff.mp n).2 m
    · exact (mem_sdiff.mp m).2 n
    · exact h (mem_sdiff.mp m).1 (mem_sdiff.mp n).1
  · intro u
    have eq : out (reserve k G) u = out (cut k G) u ∪ out (cut k (rev (extra k G))) u := by
      ext; simp [out,reserve]
    rw [eq,Nat.two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (cut_degree ..) (cut_degree ..))

theorem heavy {G : Graph V} {u v : V} {k : ℕ} (e : (u,v) ∈ G)
    (m : ¬Adj (reserve k G) u v) :
    (u,v) ∈ extra k G ∧ k < (out G u).card ∧ k < (out (rev (extra k G)) v).card := by
  have a : (u,v) ∈ extra k G := mem_sdiff.mpr ⟨e,fun b => m (.inl (mem_union_left _ b))⟩
  exact ⟨a,unpaid a,unpaid (mem_sdiff.mpr ⟨rev_eq.mpr a,fun b => m (.inr (mem_union_right _ b))⟩)⟩
end DynamicSpanners.Density
