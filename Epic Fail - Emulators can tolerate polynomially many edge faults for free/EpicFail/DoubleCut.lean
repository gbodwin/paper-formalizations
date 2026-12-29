import EpicFail.Search
import EpicFail.Cut

namespace EpicFail.Search
open EpicFail.Odd EpicFail.Cover
variable {V : Type*} [DecidableEq V] {J F P : Edges V} {xs : List V}
  {x v : V} {l : List V} {t k d : ℕ}

def used (x : V) (l : List V) := (edges x l).toFinset

theorem Path.size (p : Path J x v l) : (used x l).card = l.length := by
  rw [used,List.toFinset_card_of_nodup (edge_nodup p.simple),edges_length]

theorem Path.sub (p : Path J x v l) : used x l ⊆ J :=
  fun _ he => p.inc _ (List.mem_toFinset.mp he)

theorem Path.change (p : Path J x v l) (h : used x l ⊆ F) : Path F x v l :=
  ⟨fun _ he => h (List.mem_toFinset.mpr he),p.finish,p.simple⟩

omit [DecidableEq V] in
theorem Path.longer (p : Path J x v l) (ne : x ≠ v) : 1 ≤ l.length := by
  cases l with
  | nil => exact (ne p.finish).elim
  | cons a l => simp

theorem Path.no_direct (p : Path J x v l) (lo : 2 ≤ l.length) : s(x,v) ∉ used x l := by
  intro hm
  obtain ⟨a,rfl,eq⟩ := peel_shared p.simple p.finish (by
    rw [Sym2.eq_swap]; exact List.mem_toFinset.mp hm)
  have hn := List.nodup_cons.mp p.simple
  have pos : 0 < a.length := by simp at lo; omega
  obtain ⟨b,rfl⟩ := peel_last pos eq
  exact hn.1 (by simp)

omit [DecidableEq V] in
theorem Path.two (p : Path J x v l) (ne : x ≠ v) (no : s(x,v) ∉ J) : 2 ≤ l.length := by
  have lo := p.longer ne
  by_contra! h
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (by omega : l.length = 1)
  have hv : y = v := p.finish
  subst y
  exact no (p.inc _ (List.mem_cons_self ..))

/-- Definition 8 for arbitrary (also adjacent) distinct terminals. -/
def Request (J : Edges V) (x v : V) (t k : ℕ) (P : Edges V) (d : ℕ) :=
  ∃ l, Path J x v l ∧ used x l = P ∧
    ((d = 1 ∧ l.length ≤ t) ∨ (d = 2 ∧ 2 ≤ l.length ∧ l.length ≤ k))

theorem bounded (J : Edges V) (ne : x ≠ v) (le : k ≤ t) : Bounded J t (Request J x v t k) := by
  rintro _ _ ⟨l,p,rfl,hd⟩
  have lo := p.longer ne
  rw [p.size]
  exact ⟨p.sub,by omega⟩

def retry (J F : Edges V) (x v : V) (e : Sym2 V) :=
  (J \ F.erase e).erase s(x,v)

/-- Search once without faulty edges. For each possible single exception
restore that edge, remove the direct edge, and search again. -/
def test (J : Edges V) (xs : List V) (x v : V) (t k : ℕ) (L : List (Sym2 V)) :
    Option (List V × ℕ) :=
  let F := L.toFinset
  match search (J \ F) xs x v t with
  | some a => some (a,1)
  | none => L.findSome? fun e =>
    (search (retry J F x v e) xs x v k).map fun a => (a,2)

variable {L : List (Sym2 V)}
theorem witness (full : ∀ x, x ∈ xs) (ne : x ≠ v)
    (hit : test J xs x v t k L = some (l,d)) :
    Path J x v l ∧ Request J x v t k (used x l) d ∧ ((used x l) ∩ L.toFinset).card < d := by
  unfold test at hit
  dsimp only at hit
  cases g : search (J \ L.toFinset) xs x v t with
  | some a =>
    simp only [g,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    obtain ⟨p,le⟩ := sound full g
    have q : Path J x v a := p.change (p.sub.trans Finset.sdiff_subset)
    refine ⟨q,⟨a,q,rfl,.inl ⟨rfl,le⟩⟩,?_⟩
    have dis : Disjoint (used x a) L.toFinset :=
      Finset.disjoint_left.mpr fun _ he => (Finset.mem_sdiff.mp (p.sub he)).2
    simp [Finset.disjoint_iff_inter_eq_empty.mp dis]
  | none =>
    rw [g] at hit
    obtain ⟨_,e,_,_,h,_⟩ := List.findSome?_eq_some_iff.mp hit
    obtain ⟨a,found,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨p,le⟩ := sound full found
    have q : Path J x v a := p.change (p.sub.trans
      ((Finset.erase_subset _ _).trans Finset.sdiff_subset))
    have lo := p.two ne (Finset.notMem_erase _ _)
    refine ⟨q,⟨a,q,rfl,.inr ⟨rfl,lo,le⟩⟩,?_⟩
    have sub : used x a ∩ L.toFinset ⊆ {e} := by
      intro b hb
      obtain ⟨ha,hf⟩ := Finset.mem_inter.mp hb
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (p.sub ha)).2).2
        (Finset.mem_erase.mpr ⟨hne,hf⟩)
    exact (Finset.card_le_card sub).trans_lt (by simp)

theorem yes (full : ∀ x, x ∈ xs) (le : k ≤ t)
    (pass : test J xs x v t k L = none) : Feasible (Request J x v t k) L.toFinset := by
  unfold test at pass
  dsimp only at pass
  cases g : search (J \ L.toFinset) xs x v t with
  | some a => simp [g] at pass
  | none =>
    rw [g] at pass
    rintro P d ⟨l,p,rfl,hd⟩
    have one : 1 ≤ (used x l ∩ L.toFinset).card := by
      by_contra! bad
      have zero := Finset.card_eq_zero.mp (by omega : (used x l ∩ L.toFinset).card = 0)
      refine absent full g (p.change ?_) (by omega)
      exact fun _ he => Finset.mem_sdiff.mpr ⟨p.sub he,
        Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr zero) he⟩
    rcases hd with ⟨rfl,_⟩|⟨rfl,lo,hi⟩
    · exact one
    by_contra! bad
    obtain ⟨e,he⟩ := Finset.card_pos.mp one
    have hf := (Finset.mem_inter.mp he).2
    have no := Option.map_eq_none_iff.mp
      (List.findSome?_eq_none_iff.mp pass e (List.mem_toFinset.mp hf))
    refine absent full no (p.change ?_) hi
    intro b hb
    refine Finset.mem_erase.mpr ⟨fun eq => p.no_direct lo (eq ▸ hb),
      Finset.mem_sdiff.mpr ⟨p.sub hb,?_⟩⟩
    intro h
    obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp h
    exact hne (Finset.card_le_one.mp (by omega : (used x l ∩ L.toFinset).card ≤ 1)
      b (Finset.mem_inter.mpr ⟨hb,hb'⟩) e he)

end EpicFail.Search
