import Terminals56
set_option autoImplicit false
open Finset
open scoped Classical
namespace Private57
variable {E Q : Type} {γ c : ℕ}

/-- Double counting the required-edge incidences. The parameter c
is any positive integral upper bound on the mean load. -/
theorem light (edges : Finset E) (pairs : Finset Q) (path : Q → Finset E)
    (len : ∀ q ∈ pairs, (path q).card ≤ γ) (hc : 0<c)
    (avg : pairs.card*γ ≤ c*edges.card) :
    ∃ F : Finset E, F ⊆ edges ∧ edges.card ≤ 2*F.card ∧
      ∀ e ∈ F, (pairs.filter (fun q => e ∈ path q)).card ≤ 2*c := by
  let load (e : E) := (pairs.filter (fun q => e ∈ path q)).card
  let F := edges.filter (fun e => load e ≤ 2*c)
  let B := edges.filter (fun e => ¬ load e ≤ 2*c)
  have split : F.card+B.card=edges.card := card_filter_add_card_filter_not _
  have count : ∑ e ∈ edges, load e ≤ pairs.card*γ := by
    simp only [load,card_filter]
    rw [sum_comm]
    have h : ∑ q ∈ pairs, (edges.filter (fun e => e ∈ path q)).card ≤ pairs.card • γ :=
      sum_le_card_nsmul _ _ _ fun q u => (card_le_card (show
        edges.filter (fun e => e ∈ path q) ⊆ path q from fun _ a =>
          (mem_filter.mp a).2)).trans (len q u)
    simpa only [card_filter,nsmul_eq_mul,Nat.cast_id] using h
  have b : c*(2*B.card) ≤ c*edges.card := by
    calc
      _ = ∑ _ ∈ B, 2*c := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm c,
        Nat.mul_assoc,Nat.mul_left_comm]
      _ ≤ ∑ e ∈ B, load e := sum_le_sum fun e u => le_of_not_ge (mem_filter.mp u).2
      _ ≤ ∑ e ∈ edges, load e := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := count.trans avg
  have := Nat.le_of_mul_le_mul_left b hc
  exact ⟨F,filter_subset _ _,by omega,fun _ h => (mem_filter.mp h).2⟩

/-- The greedy conflict graph. Maximality means that every nonempty
light part is either selected itself or meets a selected light part. -/
theorem pack (F : Finset E) (pairs : Finset Q) (path : Q → Finset E)
    (len : ∀ q ∈ pairs, (path q).card ≤ γ)
    (allHit : ∀ e ∈ F, ∃ q ∈ pairs, e ∈ path q)
    (low : ∀ e ∈ F, (pairs.filter (fun q => e ∈ path q)).card ≤ 2*c) :
    ∃ S : Finset Q, S ⊆ pairs ∧ F.card ≤ S.card*γ*(2*c)*γ ∧
    ∀ q ∈ S, ∃ e ∈ path q, ∀ r ∈ S, e ∈ path r → r=q := by
  let L (q : Q) := path q ∩ F
  let OK (s : Finset Q) := (∀ q ∈ s, (L q).Nonempty) ∧
    ∀ q ∈ s, ∀ r ∈ s, ∀ e ∈ L q, e ∈ L r → q=r
  have p : (pairs.powerset.filter OK).Nonempty := ⟨∅,by simp [OK]⟩
  obtain ⟨S,h,maximal⟩ := exists_max_image _ Finset.card p
  obtain ⟨s,t,u⟩ := mem_filter.mp h
  have sub := mem_powerset.mp s
  let U := S.biUnion L
  let D (e : E) := pairs.filter (fun q => e ∈ path q)
  have dom (q : Q) (g : q ∈ pairs) (f : (L q).Nonempty) : q ∈ U.biUnion D := by
    by_contra b
    have dis (r : Q) (v : r ∈ S) (e : E) (w : e ∈ L r) (z : e ∈ L q) : False :=
      b (mem_biUnion.mpr ⟨e,mem_biUnion.mpr ⟨r,v,w⟩,mem_filter.mpr ⟨g,(mem_inter.mp z).1⟩⟩)
    have out : q ∉ S := fun v => by
      obtain ⟨e,w⟩ := f
      exact dis q v e w w
    have o : OK (insert q S) := by
      constructor
      · intro r v
        rcases mem_insert.mp v with rfl|v
        · exact f
        exact t _ v
      intro r v a j e w z
      rcases mem_insert.mp v with rfl|rv <;> rcases mem_insert.mp j with rfl|j
      · rfl
      · exact (dis _ j e z w).elim
      · exact (dis _ rv e w z).elim
      exact u _ rv _ j e w z
    have m := maximal (insert q S) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset g sub),o⟩)
    rw [card_insert_of_notMem out] at m
    omega
  have hit : F ⊆ (U.biUnion D).biUnion path := by
    intro e v
    obtain ⟨q,g,z⟩ := allHit e v
    exact mem_biUnion.mpr ⟨q,dom q g ⟨e,mem_inter.mpr ⟨z,v⟩⟩,z⟩
  have h1 : U.card ≤ S.card*γ := card_biUnion_le_card_mul S L γ
    fun q v => (card_le_card (inter_subset_left ..)).trans (len q (sub v))
  have h2 := card_biUnion_le_card_mul U D (2*c) (by
    intro e v
    obtain ⟨q,_,m⟩ := mem_biUnion.mp v
    exact low e (mem_inter.mp m).2)
  have h3 := card_biUnion_le_card_mul (U.biUnion D) path γ (by
    intro q v
    obtain ⟨e,_,m⟩ := mem_biUnion.mp v
    exact len q (mem_filter.mp m).1)
  refine ⟨S,sub,(card_le_card hit).trans (h3.trans (Nat.mul_le_mul_right _
    (h2.trans (Nat.mul_le_mul_right _ h1)))),?_⟩
  intro q v
  obtain ⟨e,w⟩ := t _ v
  exact ⟨e,(mem_inter.mp w).1,fun r j z => u _ j _ v e (mem_inter.mpr
    ⟨z,(mem_inter.mp w).2⟩) w⟩

theorem lemma57 (edges : Finset E) (pairs : Finset Q) (path : Q → Finset E)
    (len : ∀ q ∈ pairs, (path q).card ≤ γ) (hc : 0<c)
    (avg : pairs.card*γ ≤ c*edges.card) (allHit : ∀ e ∈ edges, ∃ q ∈ pairs, e ∈ path q) :
    ∃ S : Finset Q, S ⊆ pairs ∧ edges.card ≤ 2*(S.card*γ*(2*c)*γ) ∧
    ∀ q ∈ S, ∃ e ∈ path q, ∀ r ∈ S, e ∈ path r → r=q := by
  obtain ⟨F,t,a,b⟩ := light edges pairs path len hc avg
  obtain ⟨S,g,u,v⟩ := pack F pairs path len (fun e h => allHit e (t h)) b
  exact ⟨S,g,a.trans (Nat.mul_le_mul_left _ u),v⟩
end Private57
