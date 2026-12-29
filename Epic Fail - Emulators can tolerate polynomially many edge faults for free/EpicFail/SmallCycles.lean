import EpicFail.Cycles

noncomputable section
namespace EpicFail.Three
variable {V : Type*} [DecidableEq V] {a b c d e f : V}

theorem triangle_cycle (h : [a,b,c].Nodup) :
    Cycle {s(a,b), s(b,c), s(c,a)} := by
  let G := SimpleGraph.completeGraph V
  have adj (u v : V) (hne : u ≠ v) : G.Adj u v := hne
  simp at h
  let p : G.Walk a a := .cons (adj a b (by grind)) (.cons (adj b c (by grind))
    (.cons (adj c a (by grind)) .nil))
  refine ⟨G,a,p,?_,by simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil]; simp⟩
  rw [SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def]
  refine ⟨?_,(by unfold p; intro he; cases he),?_⟩
  · change [s(a,b),s(b,c),s(c,a)].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Sym2.eq_iff,List.nodup_nil]
    grind
  · change [b,c,a].Nodup
    simp; grind

theorem square_cycle (h : [a,b,c,d].Nodup) :
    Cycle {s(a,b), s(b,c), s(c,d), s(d,a)} := by
  let G := SimpleGraph.completeGraph V
  have adj (u v : V) (hne : u ≠ v) : G.Adj u v := hne
  simp at h
  let p : G.Walk a a := .cons (adj a b (by grind)) (.cons (adj b c (by grind))
    (.cons (adj c d (by grind)) (.cons (adj d a (by grind)) .nil)))
  refine ⟨G,a,p,?_,by simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil]; simp⟩
  rw [SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def]
  refine ⟨?_,(by unfold p; intro he; cases he),?_⟩
  · change [s(a,b),s(b,c),s(c,d),s(d,a)].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Sym2.eq_iff,List.nodup_nil]
    grind
  · change [b,c,d,a].Nodup
    simp; grind

theorem hexagon_cycle (h : [a,b,c,d,e,f].Nodup) :
    Cycle {s(a,b), s(b,c), s(c,d), s(d,e), s(e,f), s(f,a)} := by
  let G := SimpleGraph.completeGraph V
  have adj (u v : V) (hne : u ≠ v) : G.Adj u v := hne
  simp at h
  let p : G.Walk a a := .cons (adj a b (by grind)) (.cons (adj b c (by grind))
    (.cons (adj c d (by grind)) (.cons (adj d e (by grind)) (.cons (adj e f (by grind))
      (.cons (adj f a (by grind)) .nil)))))
  refine ⟨G,a,p,?_,by simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons, List.toFinset_nil]; simp⟩
  rw [SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def]
  refine ⟨?_,(by unfold p; intro he; cases he),?_⟩
  · change [s(a,b),s(b,c),s(c,d),s(d,e),s(e,f),s(f,a)].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Sym2.eq_iff,List.nodup_nil]
    grind
  · change [b,c,d,e,f,a].Nodup
    simp; grind

def row (B : Blocks V) (e : Sym2 V) := (B.filter (fun p => p.1 = e)).image Prod.snd

@[simp] theorem mem_row {B : Blocks V} {e g : Sym2 V} : g ∈ row B e ↔ (e,g) ∈ B := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp,rfl⟩ := Finset.mem_filter.mp hx
    exact hp
  · exact fun h => Finset.mem_image.mpr ⟨(e,g),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

structure Clean (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (f : ℕ) : Prop where
  simple : ∀ x, s(x,x) ∉ H
  inj : Set.InjOn r (H : Set (Sym2 V))
  sparse : ∀ e ∈ H, (row B e).card ≤ f
  block : ∀ C ⊆ H, Cycle C → ∀ e, Last C r e →
    (C.card ≤ 6 → ∃ a ∈ C, a ≠ e ∧ a ∈ row B e) ∧
    (C.card ≤ 4 → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
      a ∈ row B e ∧ b ∈ row B e)

variable {H : Edges V} {B : Blocks V} {r : Sym2 V → ℕ} {m : ℕ}

theorem Clean.short (h : Clean H r B m) {C : Edges V} {e g : Sym2 V}
    (hs : C ⊆ H) (hc : Cycle C) (hl : Last C r e) (hn : C.card ≤ 4) :
    ∃ a ∈ C, a ≠ e ∧ a ≠ g ∧ a ∈ row B e := by
  obtain ⟨a,ha,b,hb,ne,na,nb,ra,rb⟩ := (h.block C hs hc e hl).2 hn
  by_cases he : a = g
  · exact ⟨b,hb,nb,he ▸ Ne.symm ne,rb⟩
  · exact ⟨a,ha,na,he,ra⟩

theorem card3 {α : Type*} [DecidableEq α] {x y z : α} :
    ({x,y,z} : Finset α).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ Finset.card_le_two).trans (by decide))

theorem card4 {α : Type*} [DecidableEq α] {x y z w : α} :
    ({x,y,z,w} : Finset α).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))

theorem card6 {α : Type*} [DecidableEq α] {x y z w u v : α} :
    ({x,y,z,w,u,v} : Finset α).card ≤ 6 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ card4)))

end EpicFail.Three
