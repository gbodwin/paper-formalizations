import Better.Cluster
namespace Better
open Finset
variable {V : Type*} {G H P : Arcs V} {S : Finset V} {E : ℕ}

/-- A vertex at which a shortest route can be split. -/
def Split (G : Arcs V) (p : V × V) (s : V) :=
  ∃ a b, Short G p.1 p.2 (a+b) ∧ Nonempty (Walk G p.1 s a) ∧ Nonempty (Walk G s p.2 b)

section
variable [Fintype V] [DecidableEq V]

theorem fiber_limit {A : Type*} (T : Finset A) (f : A → V) (k : ℕ)
    (h : ∀ v, (T.filter (fun a => f a = v)).card ≤ k) :
    T.card ≤ Fintype.card V * k := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  simpa using sum_le_sum (s := univ) (g := fun _ => k) (fun v _ => h v)

/-- Directed variant of Lemma 9. From many arcs we get E out-neighbors of
one vertex, each with at least 3E incoming arcs. -/
theorem dense_neighborhood (hG : Symm G) (le : H ⊆ G)
    (large : 4 * Fintype.card V * E < H.card) :
    ∃ S : Finset V, S.card = E ∧ Diameter G S 2 ∧
      3*E^2 ≤ (H.attach.filter (fun a => a.val.2 ∈ S)).card := by
  let head := fun a : ↥H => a.val.2
  let tail := fun a : ↥H => a.val.1
  let deg := fun v => (H.attach.filter (fun a => head a = v)).card
  let big := fun a : ↥H => 3*E ≤ deg (head a)
  let T := H.attach.filter big
  have small : (H.attach.filter (fun a => ¬big a)).card ≤ Fintype.card V * (3*E) := by
    apply fiber_limit _ head
    intro v
    by_cases hv : deg v < 3*E
    · exact le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) hv.le
    · rw [filter_eq_empty_iff.mpr (by
        intro a ha eq
        apply (mem_filter.mp ha).2
        unfold big
        rw [eq]
        exact Nat.le_of_not_lt hv), card_empty]
      exact Nat.zero_le _
  have heavy : ∃ x, E ≤ (T.filter (fun a => tail a = x)).card := by
    by_contra! fail
    have h := fiber_limit T tail E (fun x => (fail x).le)
    have c := card_filter_add_card_filter_not (s := H.attach) big
    rw [card_attach] at c
    change T.card + _ = _ at c
    nlinarith
  obtain ⟨x,hx⟩ := heavy
  let U := T.filter (fun a => tail a = x)
  have eq : (U.image head).card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb hh
    exact Subtype.ext (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh)
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s := U.image head) (n := E) (by rw [eq]; exact hx)
  have nb (y) (hy : y ∈ S) : (x,y) ∈ G ∧ 3*E ≤ deg y := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hy)
    obtain ⟨ht,et⟩ := mem_filter.mp ha
    refine ⟨?_,(mem_filter.mp ht).2⟩
    rw [← et]
    exact le a.property
  refine ⟨S,sz,?_,?_⟩
  · intro y z hy hz
    exact ⟨2,le_rfl,⟨(Walk.one (hG (nb y hy).1)).join (Walk.one (nb z hz).1)⟩⟩
  · have h := sum_le_sum (s := S) (fun y hy => (nb y hy).2)
    rw [sum_const_nat (m := 3*E) (fun _ _ => rfl),sz] at h
    rw [← sum_card_fiberwise_eq_card_filter H.attach S head]
    exact le_trans (by ring_nf; exact le_rfl : 3*E^2 ≤ E*(3*E)) h
end

variable {R : Routing G H P}

theorem Label.near {e f : ↥H} (l : Label R e) (k : Label R f)
    (le : H ⊆ G) (hd : Diameter G S 2) (a : e.val.2 ∈ S) (b : f.val.2 ∈ S)
    (eq : l.d = k.d) : k.i ≤ l.i+2 := by
  obtain ⟨m,hm,⟨v⟩⟩ := hd a b
  have sh := k.shortest le
  rw [← eq] at sh
  have hi := sh ((l.toHead.mono le).join v)
  omega

theorem Label.split {e : ↥H} (l : Label R e) (le : H ⊆ G) :
    Split G l.d.val e.val.2 := by
  let r := R l.d
  refine ⟨l.i+1,r.n-(l.i+1),?_,⟨l.toHead.mono le⟩,?_⟩
  · rw [Nat.add_sub_of_le (show l.i+1 ≤ r.n from l.lt)]
    exact r.sh
  · rw [← l.head]
    exact ⟨(r.w.post _ l.lt).mono le⟩

/-- A geodesic can enter a diameter-two neighborhood at most three times.
This supplies the distinct demand count in Theorem 10. -/
theorem batch [Fintype V] (hG : Symm G) (le : H ⊆ G) (L : (e : ↥H) → Label R e)
    (large : 4 * Fintype.card V * E < H.card) :
    ∃ (S : Finset V) (Q : Arcs V), S.card = E ∧ Diameter G S 2 ∧ Q ⊆ P ∧
      Q.card = E^2 ∧ ∀ p ∈ Q, ∃ s ∈ S, Split G p s := by
  classical
  obtain ⟨S,sz,hd,arcs⟩ := dense_neighborhood hG le large
  let A := H.attach.filter (fun a => a.val.2 ∈ S)
  let D := A.image (fun a => (L a).d.val)
  have h : A.card ≤ (D ×ˢ range 3).card := by
    apply card_le_card_of_injOn (fun a => ((L a).d.val,(L a).i%3))
    · intro a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · intro a ha b hb eq
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp hb).2
      have e : (L a).d = (L b).d := Subtype.ext (congrArg Prod.fst eq)
      have r : (L a).i%3 = (L b).i%3 := congrArg Prod.snd eq
      have k := (L a).near (L b) le hd h1 h2 e
      have l := (L b).near (L a) le hd h2 h1 e.symm
      exact (L a).sameIndex (L b) le e (by omega)
  rw [card_product,card_range] at h
  have hdemand : E^2 ≤ D.card := by
    have m := arcs.trans h
    omega
  obtain ⟨Q,sub,eq⟩ := exists_subset_card_eq hdemand
  refine ⟨S,Q,sz,hd,?_,eq,?_⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp (sub hp)
    exact (L a).d.property.1
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hp)
    exact ⟨a.val.2,(mem_filter.mp ha).2,(L a).split le⟩
end Better
