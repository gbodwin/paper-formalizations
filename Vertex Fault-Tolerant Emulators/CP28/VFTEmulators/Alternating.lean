import VFTEmulators.Protection

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} {G : Graph V} {k : ℕ} {w : Sym2 V → ℕ}

/-- The new final edge is larger at an even position and smaller at an odd one.
The list stores the most recently traversed edge first. -/
def compares (j : ℕ) (a b : ℕ) := if j % 2 = 0 then a < b else b < a

inductive Alternates (G : Graph V) (w : Sym2 V → ℕ) :
    ℕ → Sym2 V → V → List (Sym2 V) → Prop
  | one {x y : V} : Adj G x y → Alternates G w 1 s(x,y) y [s(x,y)]
  | more {j : ℕ} {first last : Sym2 V} {x y : V} {p : List (Sym2 V)} :
      Alternates G w j first x (last :: p) →
      Adj G x y → s(x,y) ∉ last :: p → compares (j+1) (w last) (w s(x,y)) →
      Alternates G w (j+1) first y (s(x,y) :: last :: p)

theorem alternating_info {e : Sym2 V} {x : V} {p : List (Sym2 V)}
    (h : Alternates G w k e x p) :
    p.length = k ∧ p.Nodup ∧ p.getLast? = some e ∧ (∀ a ∈ p, a ∈ G) ∧
      ∃ last q, p = last :: q ∧ x ∈ last := by
  induction h with
  | one a =>
    exact ⟨rfl,by simp,rfl,by simpa using a.2,_,_,rfl,by simp⟩
  | more _ a ne _ ih =>
    refine ⟨by rw [List.length_cons,ih.1],List.nodup_cons.mpr ⟨ne,ih.2.1⟩,
      ?_,?_,_,_,rfl,by simp⟩
    · simpa using ih.2.2.1
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact a.2
      exact ih.2.2.2.1 _ h

theorem Alternates.mono {D : Graph V} {e : Sym2 V} {x : V} {p : List (Sym2 V)}
    (h : Alternates D w k e x p) (sub : D ⊆ G) : Alternates G w k e x p := by
  induction h with
  | one a => exact .one (a.mono sub)
  | more _ a b c ih => exact .more ih (a.mono sub) b c

variable [DecidableEq V]

/-- Reserve at most one incident edge per vertex to extend trails simultaneously. -/
theorem reserve (G : Graph V) (U : Finset V) (hu : ∀ e ∈ G, ∀ x ∈ e, x ∈ U) (j : ℕ) (hw : Set.InjOn w ↑G) :
    ∃ B : Graph V, B.card ≤ U.card ∧
      ∀ x : V, ∀ e ∈ G \ B, x ∈ e → ∃ a ∈ B, a ∈ G ∧ x ∈ a ∧ compares j (w e) (w a) := by
  classical
  let inc := fun x : V => G.filter fun e => x ∈ e
  have pick : ∀ x : V, ∃ C : Graph V, C.card ≤ 1 ∧
      ∀ e ∈ inc x, e ∉ C → ∃ a ∈ C, a ∈ inc x ∧ compares j (w e) (w a) := by
    intro x
    by_cases h : (inc x).Nonempty
    · by_cases b : j % 2 = 0
      · obtain ⟨a,ha,hi⟩ := (inc x).exists_max_image w h
        refine ⟨{a},by simp,fun e he ne =>
          ⟨a,mem_singleton_self _,ha,?_⟩⟩
        rw [compares,ite_eq_left b]
        exact lt_of_le_of_ne (hi e he) (fun eq => ne (mem_singleton.mpr
          (hw (mem_filter.mp he).1 (mem_filter.mp ha).1 eq)))
      · obtain ⟨a,ha,hi⟩ := (inc x).exists_min_image w h
        refine ⟨{a},by simp,fun e he ne =>
          ⟨a,mem_singleton_self _,ha,?_⟩⟩
        rw [compares,ite_eq_right b]
        exact lt_of_le_of_ne (hi e he) (fun eq => ne (mem_singleton.mpr
          (hw (mem_filter.mp he).1 (mem_filter.mp ha).1 eq.symm)))
    exact ⟨∅,by simp,fun e he => (h ⟨e,he⟩).elim⟩
  choose C c h using pick
  refine ⟨U.biUnion C,?_,?_⟩
  · exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 (fun x _ => c x)).trans (by simp))
  · intro x e he hx
    obtain ⟨hg,nb⟩ := mem_sdiff.mp he
    obtain ⟨a,ha,ih,cmp⟩ := h x e (mem_filter.mpr ⟨hg,hx⟩)
      (fun mem => nb (mem_biUnion.mpr ⟨x,hu e hg x hx,mem⟩))
    exact ⟨a,mem_biUnion.mpr ⟨x,hu e hg x hx,ha⟩,
      (mem_filter.mp ih).1,(mem_filter.mp ih).2,cmp⟩

def LoopFree (G : Graph V) := ∀ x y, s(x,y) ∈ G → x ≠ y

theorem many_starts (U : Finset V) (hu : ∀ e ∈ G, ∀ x ∈ e, x ∈ U) (hk : 1 ≤ k) (hg : LoopFree G) (hw : Set.InjOn w ↑G) :
    ∃ A ⊆ G, G.card ≤ A.card + (k-1)*U.card ∧
      ∀ e ∈ A, ∃ x p, Alternates G w k e x p := by
  induction k, hk using Nat.le_induction generalizing G with
  | base =>
    refine ⟨G,Subset.rfl,by simp,?_⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨_,_,.one ⟨hg x y he,he⟩⟩
  | succ j hj ih =>
    obtain ⟨B,hB,ext⟩ := reserve G U hu (j+1) hw
    obtain ⟨A,sub,size,paths⟩ := ih (G := G \ B)
      (fun _ h => hu _ (mem_sdiff.mp h).1)
      (fun x y h => hg x y (mem_sdiff.mp h).1)
      (fun _ a _ b => hw (mem_sdiff.mp a).1 (mem_sdiff.mp b).1)
    refine ⟨A,sub.trans sdiff_subset,?_,?_⟩
    · have h := card_sdiff_add_card G B
      have le := card_le_card (show G ⊆ G ∪ B from subset_union_left)
      have eq : (j-1)*U.card + U.card = j*U.card := by rw [← Nat.succ_mul,show (j-1).succ = j by omega]
      rw [Nat.add_sub_cancel]
      omega
    · intro e he
      obtain ⟨x,p,t⟩ := paths e he
      obtain ⟨_,_,_,inside,a,q,rfl,hx⟩ := alternating_info t
      obtain ⟨b,hb,hbg,xb,cmp⟩ := ext x a (inside _ (by simp)) hx
      have ne : b ∉ a :: q := fun mem => (mem_sdiff.mp (inside b mem)).2 hb
      have existsY : ∃ y, b = s(x,y) := by
        induction b using Sym2.ind with
        | _ u v =>
          rcases Sym2.mem_iff.mp xb with rfl | rfl
          · exact ⟨_,rfl⟩
          exact ⟨_,Sym2.eq_swap⟩
      obtain ⟨y,rfl⟩ := existsY
      exact ⟨_,_,.more (t.mono sdiff_subset) ⟨hg x y hbg,hbg⟩ ne cmp⟩

theorem active_starts (U : Finset V) (hu : ∀ e ∈ G, ∀ x ∈ e, x ∈ U) (hk : 1 ≤ k) (hg : LoopFree G) (hw : Set.InjOn w ↑G) :
    ∃ P : Finset (List (Sym2 V)), G.card ≤ P.card + (k-1)*U.card ∧
      ∀ p ∈ P, p.length = k ∧ p.Nodup ∧ ∃ e x, Alternates G w k e x p := by
  obtain ⟨A,_,size,h⟩ := many_starts U hu hk hg hw
  choose x p hp using h
  let g := fun e : ↥A => p e e.property
  have hi : Function.Injective g := by
    intro e j eq
    have a : (g e).getLast? = some e.val := (alternating_info (hp e e.property)).2.2.1
    have b : (g j).getLast? = some j.val := (alternating_info (hp j j.property)).2.2.1
    rw [eq,b] at a
    exact Subtype.ext (Option.some.inj a.symm)
  refine ⟨A.attach.image g,by rw [card_image_of_injective _ hi,card_attach]; exact size,?_⟩
  intro q hq
  obtain ⟨e,_,rfl⟩ := mem_image.mp hq
  have t := hp e e.property
  exact ⟨(alternating_info t).1,(alternating_info t).2.1,_,_,t⟩


variable [Fintype V]
local notation "N" => Fintype.card V

theorem lemma_3_9 (hk : 1 ≤ k) (hg : LoopFree G) (hw : Set.InjOn w ↑G) :
    ∃ P : Finset (List (Sym2 V)), G.card ≤ P.card + (k-1)*N ∧
      ∀ p ∈ P, p.length = k ∧ p.Nodup ∧ ∃ e x, Alternates G w k e x p := by
  simpa using active_starts (univ : Finset V) (fun _ _ _ _ => mem_univ _) hk hg hw

end
end VFTEmulators
