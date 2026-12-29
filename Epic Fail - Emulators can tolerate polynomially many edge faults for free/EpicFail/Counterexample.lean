import EpicFail.Lower

/-! A distinction between the pseudocode in Algorithm 1 and section 2.1. -/
noncomputable section
open scoped ENNReal
namespace EpicFail.Fan
abbrev I := Fin 10
abbrev V := I ⊕ Bool
def left (i : I) : V := .inl i
def hub (b : Bool) : V := .inr b
def edge (i : I) (b : Bool) : Sym2 V := s(left i,hub b)
def E : Edges V := Finset.univ.image fun p : I × Bool => edge p.1 p.2
def w : Weight V := fun _ => 1

@[simp] theorem edge_eq {i j : I} {b c : Bool} :
    edge i b = edge j c ↔ i = j ∧ b = c := by simp [edge, left,hub]

theorem mem (i : I) (b : Bool) : edge i b ∈ E :=
  Finset.mem_image.mpr ⟨(i,b), Finset.mem_univ _,rfl⟩

theorem size : E.card = 20 := by
  have h : Function.Injective (fun p : I × Bool => edge p.1 p.2) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    simpa using h
  rw [E,Finset.card_image_of_injective _ h]
  simp [I]

theorem simple (x : V) : s(x,x) ∉ E := by
  intro h
  obtain ⟨⟨i,b⟩,_,eq⟩ := Finset.mem_image.mp h
  simp only [edge,Sym2.eq_iff,or_self] at eq
  exact Sum.inl_ne_inr (eq.1.trans eq.2.symm)

def faults (i : I) : Edges V := {edge i false,edge i true}

theorem disconnected (i : I) (x : V) (hx : x ≠ left i) :
    dist (E \ faults i) w (left i) x = ∞ := by
  apply cut_top (· = left i) rfl hx
  intro a b ha _ h
  subst a
  obtain ⟨he,hf⟩ := Finset.mem_sdiff.mp h
  obtain ⟨⟨j,c⟩,_,eq⟩ := Finset.mem_image.mp he
  rw [← eq] at hf
  have hji : j = i := by simp [edge,left,hub] at eq; exact eq.1
  subst j
  cases c <;> simp [faults] at hf

theorem always (J : Edges V) (i : I) (b : Bool) : Need false E w 2 5 J (edge i b) := by
  refine ⟨faults i, ⟨?_,Finset.card_le_two⟩, by simp,?_⟩
  · simp [faults,Finset.insert_subset_iff,mem]
  · have hh : dist J (update (E \ faults i) w) (left i) (hub b) = ∞ := by
      apply cut_top (· = left i) rfl (by simp [hub,left])
      intro a x ha hx _
      subst a
      exact disconnected i x hx
    rw [edge,update_pair,hh,w,mul_one]
    exact lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)

theorem output {L : List (Sym2 V)} (hL : L.toFinset = E) :
    run (Need false E w 2 5) L = E := by
  apply Finset.Subset.antisymm (show run (Need false E w 2 5) L ⊆ E from hL ▸ run_sub _ _)
  intro e he
  by_contra hn
  obtain ⟨J,_,hno⟩ := skipped (List.mem_toFinset.mp (hL.symm ▸ he)) hn
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp he
  exact hno (always J i b)

def square (i j : I) : Edges V := {edge i false,edge i true,edge j false,edge j true}

theorem square_cycle {i j : I} (hne : i ≠ j) : Cycle (square i j) := by
  let G := SimpleGraph.completeGraph V
  have h (a : I) (b : Bool) : G.Adj (left a) (hub b) := by
    change left a ≠ hub b
    simp [left,hub]
  let p : G.Walk (left i) (left i) :=
    .cons (h i false) (.cons (h j false).symm (.cons (h j true) (.cons (h i true).symm .nil)))
  refine ⟨G,left i,p,?_,?_⟩
  · rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, (by unfold p; intro he; cases he), ?_⟩
    · change [s(left i,hub false),s(hub false,left j),s(left j,hub true),s(hub true,left i)].Nodup
      simp [left,hub,hne,Ne.symm hne]
    · change [hub false,left j,hub true,left i].Nodup
      simp [left,hub,Ne.symm hne]
  · simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.toFinset_cons,List.toFinset_nil]
    rw [Sym2.eq_swap (a := hub false), Sym2.eq_swap (a := hub true)]
    ext a
    simp only [square,edge,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty]
    tauto

def label : V → I
  | .inl i => i
  | .inr _ => 0

def leaf : Sym2 V → I :=
  Sym2.lift ⟨fun x y => max (label x) (label y), fun _ _ => max_comm _ _⟩

@[simp] theorem leaf_edge (i : I) (b : Bool) : leaf (edge i b) = i := by
  change max i 0 = i
  exact max_eq_left (Fin.zero_le i)

def covers (p : Sym2 V × Sym2 V) : Finset (I × I) :=
  {(leaf p.1,leaf p.2),(leaf p.2,leaf p.1)}

theorem cross {i j : I} {e a b : Sym2 V}
    (he : e ∈ square i j) (ha : a ∈ square i j) (hb : b ∈ square i j)
    (hea : e ≠ a) (heb : e ≠ b) (hab : a ≠ b) :
    (i,j) ∈ covers (e,a) ∨ (i,j) ∈ covers (e,b) := by
  simp only [square,Finset.mem_insert,Finset.mem_singleton] at he ha hb
  simp only [covers,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  grind [leaf_edge]

theorem count {B : Blocks V} {r : Sym2 V → ℕ} (ho : Ordered E w r) (hd : Double E r 3 B) :
    45 ≤ B.card := by
  have sub : (Finset.univ : Finset I).offDiag ⊆ B.biUnion covers := by
    rintro ⟨i,j⟩ hij
    have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
    have hs : square i j ⊆ E := by
      simp [square, Finset.insert_subset_iff,mem]
    have hsize : (square i j).card ≤ 4 := by
      unfold square
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    obtain ⟨e,he,hm⟩ := Finset.exists_max_image (square i j) r
      ⟨edge i false,Finset.mem_insert_self _ _⟩
    have hl : Last (square i j) r e := by
      refine ⟨he,?_⟩
      intro a ha
      obtain ⟨hne',ha'⟩ := Finset.mem_erase.mp ha
      exact lt_of_le_of_ne (hm a ha') (fun h => hne' (ho.1 (hs ha') (hs he) h))
    obtain ⟨a,ha,b,hb,hab,hea,heb⟩ := (hd.2 _ hs (square_cycle hne) e hl).2 hsize
    have distinct : ∀ c, (e,c) ∈ B → e ≠ c := by
      intro c h eq
      have hr : r c < r e := (Finset.mem_filter.mp (hd.1 _ h).2).2
      exact hr.ne' (congrArg r eq)
    rcases cross he ha hb (distinct _ hea) (distinct _ heb) hab with h|h
    · exact Finset.mem_biUnion.mpr ⟨_,hea,h⟩
    · exact Finset.mem_biUnion.mpr ⟨_,heb,h⟩
  have hu : (B.biUnion covers).card ≤ B.card * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa [smul_eq_mul] using B.sum_le_card_nsmul (fun p => (covers p).card) 2
      (fun _ _ => Finset.card_le_two)
  have hc := (Finset.card_le_card sub).trans hu
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Literal Algorithm 1 contradicts Lemma 3.2 at f=2, k=3.
All tie orders give the same obstruction. -/
theorem literal_counterexample :
    ∃ L : List (Sym2 V), L.Nodup ∧ Sorted L w ∧ L.toFinset = E ∧
      let H := run (Need false E w 2 (2*3-1)) L
      H = E ∧ EFT E H w 2 5 ∧
      ¬ ∃ B, Double H (rank L) 3 B ∧ B.card ≤ 2 * H.card := by
  obtain ⟨L,hn,hs,hL⟩ := sorted_exists E w
  refine ⟨L,hn,hs,hL,output hL,algorithm_one_correct (k := 3) false hL (by decide),?_⟩
  change ¬ ∃ B, Double (run (Need false E w 2 5) L) (rank L) 3 B ∧
    B.card ≤ 2 * (run (Need false E w 2 5) L).card
  rw [output hL, size]
  rintro ⟨B,hb,hc⟩
  have ho := ordered_list hn hs
  rw [hL] at ho
  have := count ho hb
  omega

end EpicFail.Fan
