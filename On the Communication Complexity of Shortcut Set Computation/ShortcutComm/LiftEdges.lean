import ShortcutComm.Bypass
import ShortcutComm.Connectors
import ShortcutComm.Sampling

/-! Lemma 28. Two directions of connectors use the very same public
search certificates. Reversing the paths selects the last vertex. -/

namespace ShortcutComm

variable {V : Type} {x y : V} {G T : Graph V} {D : ℕ}

theorem Within.reverse (h : Within G D x y) : Within (rev G) D y x := by
  obtain ⟨k,hk,w⟩ := h
  exact ⟨k,hk,w.reverse⟩

namespace Lift
open Bypass Connectors Initial Sampling
noncomputable section

variable [DecidableEq V] {p : List V} {P : List (List V)} {R : Finset V} {s : State V} {K : ℕ}

def flip (e : Edges V) := e.image Prod.swap

theorem flip_rel (e : Edges V) : rel (flip e) = rev (rel e) := by
  funext u v
  apply propext
  simp [flip,rel,rev,Prod.ext_iff,and_comm]

omit [DecidableEq V] in
theorem rev_data (h : Data G P T) : Data (rev G) (P.map List.reverse) (rev T) := by
  refine ⟨fun _ _ e => (h.sound _ _ e).reverse,?_,?_⟩
  · intro q hq v hv u w
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (h.outgoing p hp v (List.mem_reverse.mp hv) u w.reverse).reverse
  · intro q hq u hu v w
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (h.incoming p hp u (List.mem_reverse.mp hu) v w.reverse).reverse

omit [DecidableEq V] in
theorem rev_chain (h : p.Pairwise (Reach G)) : p.reverse.Pairwise (Reach (rev G)) := by
  rw [List.pairwise_reverse]
  exact h.imp (fun e => e.reverse)

def exits (T : Graph V) (R : Finset V) (P : List (List V)) :=
  flip (edges (rev T) R (P.map List.reverse))

theorem exit_covers (ht : Data G P T) (hy : y ∈ R) (hp : p ∈ P)
    (hc : p.Pairwise (Reach G)) (hx : x ∈ p) (w : Reach G x y) :
    ∃ b ∈ p, Within (rel (exits T R P)) 1 b y ∧ Reach G x b := by
  obtain ⟨b,hb,hv,hw⟩ := (rev_data ht).covers hy (List.mem_map_of_mem hp)
    (rev_chain hc) (List.mem_reverse.mpr hx) w.reverse
  rw [exits,flip_rel]
  exact ⟨b,List.mem_reverse.mp hb,hv.reverse,hw.reverse⟩

variable [Fintype V]

def extra (P : List (List V)) (T : Graph V) (R : Finset V) :=
  H₀ P ∪ (edges T R P ∪ exits T R P)

theorem rel_extra (P : List (List V)) (T : Graph V) (R : Finset V) :
    rel (extra P T R) = rel (H₀ P) ⊔ (rel (edges T R P) ⊔ rel (exits T R P)) := by
  rw [extra,rel_union,rel_union]

theorem sound (hg : DAG G) (hs : Invariant G K s) (ht : Data G s.paths T) :
    rel (extra s.paths T R) ≤ Ahead G := by
  rw [rel_extra]
  refine sup_le ?_ (sup_le (edges_sound ht.sound _ _) ?_)
  · intro a b e
    obtain ⟨p,hp,h⟩ := member e
    obtain ⟨hc,hn,_⟩ := hs.paths p hp
    exact (one_spec hg hc hn).1.sound _ _ h
  · rw [exits,flip_rel]
    intro a b e
    have h := edges_sound (rev_data ht).sound R (s.paths.map List.reverse) b a e
    exact ⟨Ne.symm h.1,h.2.reverse⟩

theorem two (hg : DAG G) (hs : Invariant G K s) (hp : p ∈ s.paths)
    (hx : x ∈ p) (hy : y ∈ p) (w : Reach G x y) :
    Within (rel (H₀ s.paths)) 2 x y := by
  obtain ⟨hc,hn,_⟩ := hs.paths p hp
  exact ((one_spec hg hc hn).1.hops x hx y hy w).mono (rel_mono (one_sub _ hp))

theorem size_extra (hg : DAG G) (hs : Invariant G K s)
    (hl : s.paths.length ≤ D) (hd : 1 ≤ D) (hn : D ≤ Fintype.card V)
    {h : ℕ} (hr : R ∈ samples Finset.univ D h) (T : Graph V) :
    (extra s.paths T R).card ≤ (depth V + 1 + 2 * (32*h+1)) * Fintype.card V := by
  have h0 : (H₀ s.paths).card ≤ (depth V + 1) * Fintype.card V := by
    refine le_trans (all_card _ (fun p hp => (one_spec hg (hs.paths p hp).1
      (hs.paths p hp).2.1).2)) ?_
    rw [total_length (fun p hp => (hs.paths p hp).2.1) hs.separate]
    exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)
  have h1 : s.paths.length * R.card ≤ (32*h+1) * Fintype.card V := by
    have he := (sample_mem.mp hr).2
    rw [Finset.card_univ] at he
    rw [he,Nat.mul_comm, Nat.add_mul,Nat.one_mul]
    exact le_trans (Nat.mul_le_mul_left _ hl)
      (le_trans (size_mul _ _ hd) (Nat.add_le_add_left hn _))
  have h2 := edges_card (rev T) R (s.paths.map List.reverse)
  rw [List.length_map] at h2
  unfold extra exits flip
  refine le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add h0
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (le_trans (edges_card _ _ _) h1)
      (le_trans Finset.card_image_le (le_trans h2 h1))))) ?_)
  rw [Nat.add_mul (depth V + 1),Nat.mul_assoc 2,Nat.two_mul]

end
end Lift
end ShortcutComm
