import ShortcutComm.TwoHop
import ShortcutComm.Cover

/-! The deterministic H₀ of Algorithm 1. The cover is shared, so this stage
needs no communication. We include every consecutive edge explicitly. -/

namespace ShortcutComm
namespace Initial

variable {V : Type} [DecidableEq V] {G : Graph V} {q : List V}
  {Q : List (List V)} {D : ℕ} {M : Finset V}

def links : List V → Edges V
  | x :: y :: xs => insert (x,y) (links (y :: xs))
  | _ => ∅

theorem links_card (p : List V) : (links p).card ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      rw [links,List.length_cons]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)

theorem links_cons (x : V) (p : List V) : links p ⊆ links (x :: p) := by
  cases p with
  | nil => exact Finset.Subset.refl _
  | cons y ys => rw [links]; exact Finset.subset_insert _ _

theorem links_eq (p : List V) : rel (links p) = pathEdges p := by
  apply le_antisymm
  · induction p with
    | nil => exact fun _ _ h => False.elim (Finset.notMem_empty _ h)
    | cons x xs ih =>
      cases xs with
      | nil => exact fun _ _ h => False.elim (Finset.notMem_empty _ h)
      | cons y ys =>
        intro u v h
        change (u,v) ∈ insert (x,y) (links (y :: ys)) at h
        rcases Finset.mem_insert.mp h with he | he
        · cases he; exact ⟨[],ys,rfl⟩
        · exact pathEdges_cons x _ _ _ (ih _ _ he)
  · rintro x y ⟨a,b,ha⟩
    subst p
    induction a with
    | nil => exact Finset.mem_insert_self _ _
    | cons z a ih => exact links_cons z _ ih

omit [DecidableEq V] in
theorem ordered (h : q.Pairwise (Reach G)) (hn : q.Nodup) : q.Pairwise (Ahead G) := by
  induction q with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hp⟩ := List.pairwise_cons.mp h
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    exact List.pairwise_cons.mpr ⟨fun y hy => ⟨fun e => hne (e.symm ▸ hy), hx y hy⟩, ih hp hn⟩

omit [DecidableEq V] in
theorem links_ahead (h : q.Pairwise (Ahead G)) : pathEdges q ≤ Ahead G := by
  rintro x y ⟨a,b,he⟩
  subst q
  exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 _ List.mem_cons_self

def one (k : ℕ) (p : List V) := links p ∪ TwoHop.build k p

def all (k : ℕ) : List (List V) → Edges V
  | [] => ∅
  | p :: ps => one k p ∪ all k ps

theorem one_sub {p : List V} (k : ℕ) (hp : p ∈ Q) : one k p ⊆ all k Q := by
  induction Q with
  | nil => simp at hp
  | cons q qs ih =>
    rw [all]
    rcases List.mem_cons.mp hp with he | hm
    · subst q; exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hm) Finset.subset_union_right

theorem member {e : V × V} {k : ℕ} (h : e ∈ all k Q) : ∃ p ∈ Q, e ∈ one k p := by
  induction Q with
  | nil => simp [all] at h
  | cons q qs ih =>
    rw [all] at h
    rcases Finset.mem_union.mp h with he | he
    · exact ⟨q,List.mem_cons_self,he⟩
    · obtain ⟨p,hp,he⟩ := ih he
      exact ⟨p,List.mem_cons_of_mem _ hp,he⟩

theorem total_length (hp : ∀ p ∈ Q, p.Nodup)
    (hs : Q.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)) :
    Q.flatten.length = (Cover.pathSet Q).card := by
  induction Q with
  | nil => simp [Cover.pathSet]
  | cons p ps ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hs
    have he : Disjoint p.toFinset (Cover.pathSet ps) := by
      rw [Finset.disjoint_left]
      intro x hx hm
      obtain ⟨q,hq,hxq⟩ := Cover.mem_pathSet.mp hm
      exact Finset.disjoint_left.mp (hd q hq) hx (List.mem_toFinset.mpr hxq)
    rw [List.flatten_cons,List.length_append,Cover.pathSet_cons,Finset.card_union_of_disjoint he,
      List.toFinset_card_of_nodup (hp _ List.mem_cons_self)]
    exact congrArg (_ + ·) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hs)

theorem all_card (k : ℕ) (hp : ∀ p ∈ Q, (one k p).card ≤ (k+1)*p.length) :
    (all k Q).card ≤ (k+1) * Q.flatten.length := by
  induction Q with
  | nil => simp [all]
  | cons p ps ih =>
    rw [all,List.flatten_cons,List.length_append,Nat.mul_add]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hp _ List.mem_cons_self)
      (ih fun q hq => hp q (List.mem_cons_of_mem _ hq)))

variable [Fintype V]

def depth (V : Type) [Fintype V] := Nat.clog 2 (Fintype.card V + 1)

theorem one_spec (hg : DAG G) (hc : q.Pairwise (Reach G)) (hn : q.Nodup) :
    TwoHop.Spec G q (one (depth V) q) ∧
      (one (depth V) q).card ≤ (depth V + 1) * q.length := by
  have hlen : q.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hn]; exact Finset.card_le_univ _
  have hbound : q.length < 2^(depth V) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hlen) (Nat.le_pow_clog (by decide) _)
  obtain ⟨hs,hb⟩ := TwoHop.build_spec hg (depth V) q (ordered hc hn) hbound
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [one,rel_union,links_eq]
    exact sup_le (links_ahead (ordered hc hn)) hs.sound
  · intro x hx y hy w
    rw [one,rel_union]
    exact (hs.hops x hx y hy w).mono le_sup_right
  · rw [Nat.succ_mul, Nat.add_comm]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (links_card q) hb)

def H₀ (Q : List (List V)) := all (depth V) Q

theorem spec (hg : DAG G) (hc : Cover.Result G D M Q) :
    rel (H₀ Q) ≤ Ahead G ∧
    (H₀ Q).card ≤ (depth V + 1) * Fintype.card V ∧
    (∀ p ∈ Q, pathEdges p ≤ rel (H₀ Q)) ∧
    (∀ p ∈ Q, ∀ x ∈ p, ∀ y ∈ p, Reach G x y → Within (rel (H₀ Q)) 2 x y) := by
  have h1 (p : List V) (hp : p ∈ Q) := one_spec hg (hc.paths p hp).chain (hc.paths p hp).simple
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨p,hp,he⟩ := member hxy
    exact (h1 p hp).1.sound _ _ he
  · refine le_trans (all_card _ (fun p hp => (h1 p hp).2)) ?_
    rw [total_length (fun p hp => (hc.paths p hp).simple) hc.separate]
    exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)
  · intro p hp
    rw [← links_eq]
    exact rel_mono (Finset.Subset.trans Finset.subset_union_left (one_sub _ hp))
  · intro p hp x hx y hy w
    exact ((h1 p hp).1.hops x hx y hy w).mono (rel_mono (one_sub _ hp))

end Initial
end ShortcutComm
