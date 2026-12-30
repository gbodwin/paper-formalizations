import OnlineFront
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}

theorem clear (h : BestRoute B H x y w) : Clear B (x::w.map Prod.snd) := by
  induction w generalizing x with
  | nil => simp [Clear,Front]
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    intro z t k c
    rcases k with ⟨rfl,d⟩|u
    · obtain ⟨l,v,m⟩ := save h.1 d c
      exact Nat.not_le.mpr m (h.2 l v)
    exact ih (tailBest h) u c

theorem Trail.serve (h : Trail B H x y w) (p : B⊆H) :
    ∀ ⦃z t⦄, Front (x::w.map Prod.snd) z t → Connect H z t := by
  induction h with
  | stop => simp [Front]
  | @go x a b y w u e _ ih =>
    intro z t k
    rcases k with ⟨rfl,j⟩|d
    · have q := (u.grow p).join (direct e)
      rcases List.mem_cons.mp j with rfl|m
      · exact q
      exact q.join (ih (.inl ⟨rfl,m⟩))
    exact ih d

theorem Trail.inside (h : Trail B H x y w) (v : Within H vs) (m : x∈vs) :
    x::w.map Prod.snd ⊆ vs := by
  apply List.cons_subset.mpr
  refine ⟨m,?_⟩
  intro z b
  obtain ⟨e,i,rfl⟩ := List.mem_map.mp b
  exact (v e (h.fits i)).2

theorem fresh (h : BestRoute B H x y w) : ∀ e∈w, e∉B := by
  induction w generalizing x with
  | nil => simp
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    intro j k
    rcases List.mem_cons.mp k with rfl|n
    · intro g
      have u := h.1
      cases u with
      | go v _ t =>
        exact Nat.not_succ_le_self _ (h.2 _ (t.pre (v.join (direct g))))
    exact ih (tailBest h) j n

theorem added (b : B.Nodup) (u : Reply F B H x y) (h : BestRoute B H x y w)
    (m : Small B H x y) : H.length=B.length+w.length := by
  have i : B++w⊆H := List.append_subset.mpr ⟨u.keep,h.1.fits⟩
  have nd : (B++w).Nodup := by
    refine List.nodup_append.mpr ⟨b,?_,?_⟩
    · have pair := (List.nodup_cons.mp (clear h).nodup).2
      exact (List.pairwise_map.mp pair).imp (fun ne eq => ne (congrArg Prod.snd eq))
    · intro e j f n eq
      exact fresh h f n (eq ▸ j)
  have t : B⊆B++w := List.subset_append_left _ _
  have k := m _ t i (h.1.run t (List.subset_append_right _ _))
  simpa only [List.length_append] using Nat.le_antisymm (u.nd.length_le_of_subset k)
    (nd.length_le_of_subset i)

end Bridge.Clean.Distance.Online
