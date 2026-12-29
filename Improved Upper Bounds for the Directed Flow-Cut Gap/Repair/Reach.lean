import Repair.Dual
namespace Directed.Difference
open Finset Program
variable {V : Type} [LinearOrder V] [Fintype V] {c : V → V → ℚ} {d : V → ℚ}
    {D : Arcs V} {a b : V}

def route (c : V → V → ℚ) (d : V → ℚ) (D : Arcs V) (a b : V) :=
  best (link c d D) univ (fun _ => (1:ℚ)) a b

def reach (c : V → V → ℚ) (d : V → ℚ) (D : Arcs V) (a : V) :=
  univ.filter (fun b => (route c d D a b).isSome)

theorem reached : b ∈ reach c d D a ↔ Can (link c d D) univ a b := by
  rw [reach,mem_filter]
  constructor
  · intro e
    obtain ⟨l,q⟩ := Option.isSome_iff_exists.mp e.2
    obtain ⟨p,m⟩ := dp_path (show best _ _ _ _ _ = some l from q)
    exact p.can m
  intro p
  obtain ⟨z,m,_⟩ := best_min (fun _ => zero_le_one (α:=ℚ)) (Subset.refl _) p
  exact ⟨mem_univ _,Option.isSome_iff_exists.mpr ⟨z,m⟩⟩

theorem traced {l} (e : route c d D a b = some l) :
    Trace (link c d D) a b l ∧ (a::l).Nodup ∧ l.length ≤ Fintype.card V := by
  have p := (dp_path (show best _ _ _ _ _ = some l from e)).1
  have q := (p.can (S:=l.toFinset) fun _ h => List.mem_toFinset.mpr h).trim
  obtain ⟨t,m,z⟩ := best_min (fun _ => zero_le_one (α:=ℚ)) (subset_univ _) q
  have et := Option.some.inj (e.symm.trans m)
  subst t
  have low : l.length ≤ ((l.toFinset.erase a).erase b).card := by simpa [len] using z
  have u := low.trans (card_le_card (erase_subset ..))
  have h := u.trans (card_le_card (erase_subset ..))
  have d := List.toFinset_card_le (l:=l)
  refine ⟨p,List.nodup_cons.mpr ⟨?_,(Multiset.toFinset_card_eq_card_iff_nodup (m:=(l:Multiset V))).mp (le_antisymm d h)⟩,
    h.trans (card_le_univ _)⟩
  intro m
  have lt := card_erase_lt_of_mem (List.mem_toFinset.mpr m)
  omega

theorem extend (m : b ∈ reach c d D a) {z} (p : link c d D b z) : z ∈ reach c d D a :=
  reached.mpr ((reached.mp m).join (mem_univ _) (.edge p))

theorem carry {d' : V → ℚ}
    (pres : ∀ i ∈ reach c d D a, ∀ j, link c d D i j → link c d' D i j) :
    reach c d D a ⊆ reach c d' D a := by
  have aux {x y : V} (p : Can (link c d D) univ x y) :
      x ∈ reach c d D a → Can (link c d' D) univ x y := by
    induction p with
    | refl => exact fun _ => .refl _
    | edge e => exact fun m => .edge (pres _ m _ e)
    | step e hv _ ih => exact fun m => .step (pres _ m _ e) hv (ih (extend m e))
  exact fun _ m => reached.mpr (aux (reached.mp m) (reached.mpr (.refl _)))
end Directed.Difference
