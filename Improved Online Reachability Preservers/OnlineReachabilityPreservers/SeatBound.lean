import OnlineReachabilityPreservers.SeatTile

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset
variable {I : Type*} [DecidableEq I] {r : I → I → Prop} {s c u : Finset I} {k : ℕ}

theorem Pack.mono (h : Pack r s k) (sub : s ⊆ c) : Pack r c k := by
  induction h generalizing c with
  | stop => exact .stop _
  | step small tile _ ih =>
    exact .step (small.trans sub) tile (ih (fun _ m =>
      mem_sdiff.mpr ⟨sub (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩))

theorem Pack.bound (h : Pack r s k) (f : Single r s) (sub : u ⊆ s)
    (ok : Free r u) : u.card + k ≤ s.card := by
  induction h generalizing u with
  | stop => simpa using card_le_card sub
  | @step s c k small tile _ ih =>
    have part : u \ c ⊆ s \ c := fun _ m =>
      mem_sdiff.mpr ⟨sub (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩
    have a := ih (f.mono sdiff_subset) part (ok.mono sdiff_subset)
    have b := tile.loss (f.mono small) (show u ∩ c ⊆ c from fun _ m => (mem_inter.mp m).2)
      (ok.mono (fun _ m => (mem_inter.mp m).1))
    have d := card_sdiff_add_card_inter u c
    rw [card_sdiff_of_subset small] at a
    have := card_le_card small
    omega

theorem Pack.pairs (h : Pack r s k) (acyclic : ∀ t ⊆ s, ¬Closed r t) :
    2*k ≤ s.card := by
  induction h with
  | stop => simp
  | @step s c k sub tile _ ih =>
    have small := ih (fun t ht => acyclic t (ht.trans sdiff_subset))
    have two : c.card = 2 := by
      rcases tile with ⟨i,j,ne,_,rfl⟩|ring
      · simp [ne]
      exact (acyclic _ sub ring.1).elim
    rw [card_sdiff_of_subset sub] at small
    have := card_le_card sub
    omega

theorem Closed.out (h : Closed r c) (f : Single r c) {i} (m : i ∈ c) :
    ∃ j ∈ c, r i j := by
  obtain ⟨p,_,im,t⟩ := h.perm f
  obtain ⟨j,hj,e⟩ := mem_image.mp (show i ∈ c.image p by rwa [im])
  exact ⟨j,hj,e ▸ t j hj⟩

theorem Closed.separate (h : Closed r s) (f : Single r s) (sub : c ⊆ s)
    (cc : Closed r c) {i j} (hi : i ∈ s) (hj : j ∈ s) (e : r i j) :
    i ∈ c ↔ j ∈ c := by
  constructor
  · intro m
    obtain ⟨k,mk,g⟩ := cc.out (f.mono sub) m
    exact f i hi k (sub mk) j hj g e ▸ mk
  intro m
  obtain ⟨p,_,im,a⟩ := h.perm f
  have get (x y) (mx : x ∈ s) (my : y ∈ s) (edge : r x y) : p y = x := by
    obtain ⟨w,mw,eq⟩ := mem_image.mp (show x ∈ s.image p by rwa [im])
    subst x
    rw [f _ mx y my w mw edge (a w mw)]
  obtain ⟨v,mv,b⟩ := cc.2 j m
  rw [← get i j hi hj e,get v j (sub mv) hj b]
  exact mv

omit [DecidableEq I] in
theorem Closed.ring (h : Closed r s) : ∃ c ⊆ s, Ring r c := by
  classical
  let L := s.powerset.filter (Closed r)
  have mem (t) : t ∈ L ↔ t ⊆ s ∧ Closed r t := by simp [L]
  obtain ⟨c,hc,small⟩ := exists_min_image L card ⟨s,(mem s).mpr ⟨Subset.rfl,h⟩⟩
  obtain ⟨sub,cl⟩ := (mem c).mp hc
  refine ⟨c,sub,cl,fun t ht st => ?_⟩
  exact (card_lt_card ht).not_ge (small t ((mem t).mpr ⟨ht.1.trans sub,st⟩))

end OnlineReachabilityPreservers.Seat
