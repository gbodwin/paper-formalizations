import RestorableShortestPaths.CorePackets

/-!
# Earlier broadcasts along shortest-path trees

The complete-information schedule is used only in the proof. Following
one shortest-path edge away from a source increases its distance by one.
Every source preceding it in the first row still precedes it in the second,
so the rank cannot decrease. Thus the parent broadcasts strictly earlier.
-/

namespace RestorableShortestPaths.Distributed

variable {n bits k D : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
    {π : Scheme (Fin n)} {S : Finset (Fin n)} {s t x y : Fin n}
    {a b : Label n} {p : Route (Fin n)}

def label (w : Arc (Fin n) → Int) (p : Route (Fin n)) : Label n :=
  ⟨p.length,cost w p,p.getLast?.map Prod.fst⟩

noncomputable def reference (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (π : Scheme (Fin n))
    (S : Finset (Fin n)) (x : Fin n) : Row n := by
  classical
  exact fun s => if s ∈ S ∧ Reach G s x then some (label w (π s x)) else none

theorem reference_iff : reference G w π S x s = some a ↔
    s ∈ S ∧ Reach G s x ∧ a = label w (π s x) := by
  classical
  unfold reference
  split <;> simp_all [eq_comm]

theorem reference_hit (hs : s ∈ S) (hr : Reach G s x) (w : Arc (Fin n) → Int)
    (π : Scheme (Fin n)) : reference G w π S x s = some (label w (π s x)) :=
  reference_iff.mpr ⟨hs,hr,rfl⟩

noncomputable def deadline (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (π : Scheme (Fin n))
    (S : Finset (Fin n)) (x s : Fin n) : Nat :=
  slot (reference G w π S x) s (label w (π s x))

structure Link (G : Graph (Fin n)) (π : Scheme (Fin n)) (s y x : Fin n) : Prop where
  reach : Reach G s y
  edge : G.adj y x
  path : π s x = π s y ++ [(y,x)]

theorem Link.target (h : Link G π s y x) : Reach G s x := by
  obtain ⟨p,hp⟩ := h.reach
  exact (hp.append (.single h.edge)).reach

theorem link_or_root (hg : Generated G w π) (hr : Reach G s x) :
    s = x ∨ ∃ y, Link G π s y x := by
  cases h : (π s x).length with
  | zero => exact Or.inl (BFS.zero_length hg hr h)
  | succ k =>
    obtain ⟨y,hy,_,ha,he⟩ := BFS.parent hg hr h
    exact Or.inr ⟨y,hy,ha,he⟩

theorem edge_length (hg : Generated G w π) (hr : Reach G t y) (he : G.adj y x) :
    Reach G t x ∧ (π t x).length ≤ (π t y).length + 1 := by
  have hp := (hg.hit hr).shortest.walk.append (.single he)
  exact ⟨hp.reach,by simpa using (hg.hit hp.reach).shortest.min _ hp⟩

theorem Link.earlier (h : Link G π s y x) (hg : Generated G w π) (hs : s ∈ S) :
    deadline G w π S y s < deadline G w π S x s := by
  have hl : (π s x).length = (π s y).length+1 := by rw [h.path];simp
  have hsub : prior (reference G w π S y) s ⊆ prior (reference G w π S x) s := by
    intro t ht
    obtain ⟨a,ha,hbefore⟩ := (prior_iff (reference_hit hs h.reach w π)).mp ht
    obtain ⟨hts,hr,rfl⟩ := reference_iff.mp ha
    obtain ⟨hr',hlt⟩ := edge_length hg hr h.edge
    refine (prior_iff (reference_hit hs h.target w π)).mpr ⟨_,reference_hit hts hr' w π,?_⟩
    simp only [Before,label] at hbefore ⊢
    omega
  have hr : rank (reference G w π S y) s ≤ rank (reference G w π S x) s :=
    Finset.card_le_card hsub
  simp only [deadline,slot,label]
  omega

/-- A hop-diameter upper bound. It also allows disconnected inputs by
using the maximum diameter of a connected component. -/
def Diameter (G : Graph (Fin n)) (D : Nat) : Prop :=
  ∀ s x, Reach G s x → ∃ p, Walk G s x p ∧ p.length ≤ D

theorem rank_bound (hs : s ∈ S) (hr : Reach G s x) (w : Arc (Fin n) → Int)
    (π : Scheme (Fin n)) : rank (reference G w π S x) s < S.card := by
  have hsub : prior (reference G w π S x) s ⊆ S := by
    intro t ht
    obtain ⟨b,hb,_⟩ := (prior_iff (reference_hit hs hr w π)).mp ht
    exact (reference_iff.mp hb).1
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨_,hs,self_absent (reference_hit hs hr w π)⟩)

theorem deadline_bound (hg : Generated G w π) (hD : Diameter G D)
    (hs : s ∈ S) (hr : Reach G s x) : deadline G w π S x s ≤ D + S.card - 1 := by
  obtain ⟨p,hp,hp'⟩ := hD s x hr
  have hl := (hg.hit hr).shortest.min _ hp
  have h := rank_bound hs hr w π
  simp only [deadline,slot,label]
  omega

/-- Every required scaled distance can be encoded in one b-bit word. -/
def Fits (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (π : Scheme (Fin n)) (bits : Nat) : Prop :=
  ∀ {s x}, Reach G s x → 0 ≤ cost w (π s x) ∧ cost w (π s x) < (2 : Int)^bits

theorem receive_eq (hg : Generated G w π) (hf : Fits G w π bits) (hr : Reach G s y)
    (x : Fin n) :
    receive y (w (y,x)) (packet bits s (label w (π s y))) = label w (π s y ++ [(y,x)]) := by
  have hl := List.Nodup.length_le_card (hg.hit hr).shortest.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Fintype.card_fin] at hl
  have h := hf hr
  have ht : (cost w (π s y)).toNat < 2^bits := by
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg h.1,Int.natCast_pow]
    exact h.2
  simp [receive,packet,label,Nat.mod_eq_of_lt (show (π s y).length < n+1 by omega),
    Nat.mod_eq_of_lt ht,Int.toNat_of_nonneg h.1]

end RestorableShortestPaths.Distributed
