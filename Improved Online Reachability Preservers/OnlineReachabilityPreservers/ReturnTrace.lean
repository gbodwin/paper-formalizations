import OnlineReachabilityPreservers.ReturnCover

/-! Track both endpoints of every comparison. The second component of
a pattern records all possible original landings of the same terminal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p h T : ℕ} {rows kept : Fin p → List V}

inductive Trace (rows : Fin p → List V) : V → V → List (Fin p) → Finset (Fin p × V) → Prop
  | nil (x : V) : Trace rows x x [] ∅
  | cons {i x y z a A} : Before rows i x y → Trace rows y z a A →
      Trace rows x z (i::a) (insert (i,x) (insert (i,y) A))

omit [Fintype V] in
theorem trace_of_route {x y : V} {a : List (Fin p)} {E : Finset (Fin p × V)}
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (avoid : ∀ i v, v ∈ kept i → (i,v) ∉ E)
    (r : Route kept x y a) :
    ∃ A, Trace rows x y a A ∧ A.card ≤ 2*a.length ∧ Disjoint A E := by
  induction r with
  | nil => exact ⟨∅,.nil _,by simp,by simp⟩
  | @cons i x y z a step _ ih =>
    obtain ⟨A,tr,small,miss⟩ := ih
    refine ⟨_,.cons (listBefore_of_sublist (ss _) (sub _) step) tr,?_,?_⟩
    · have := card_insert_le (i,x) (insert (i,y) A)
      have := card_insert_le (i,y) A
      rw [List.length_cons]
      omega
    simp [disjoint_insert_left,avoid i x step.1,avoid i y step.2.1,miss]

abbrev Pattern (p : ℕ) (V : Type*) := Finset (Fin p × V) × Finset V

def SparseCycle (rows : Fin p → List V) (h T : ℕ) (e : Pattern p V) : Prop :=
  e.1.card ≤ 2*(h+1) ∧ e.2.card < T ∧
  ∃ t : Fin p × V, ∃ x a A, e.2 = land rows h t ∧ x ∈ e.2 ∧
    e.1 = insert (t.1,x) (insert t A) ∧ Before rows t.1 x t.2 ∧
    Trace rows t.2 x a A ∧ a.Nodup ∧ (∀ r ∈ a, r < t.1) ∧ a.length ≤ h

theorem trace_cycle {E : Finset (Fin p × V)}
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (avoid : ∀ i v, v ∈ kept i → (i,v) ∉ E)
    (t : Fin p × V) (hit : (land kept h t).Nonempty) (small : (land rows h t).card < T) :
    ∃ A, SparseCycle rows h T (A,land rows h t) ∧ Disjoint A E := by
  obtain ⟨x,hx⟩ := hit
  obtain ⟨first,a,ret,nd,early,len⟩ := (mem_filter.mp hx).2
  obtain ⟨A,tr,size,off⟩ := trace_of_route ss sub avoid ret
  refine ⟨insert (t.1,x) (insert t A),⟨?_,small,t,x,a,A,rfl,land_mono ss sub t hx,rfl,
    listBefore_of_sublist (ss _) (sub _) first,tr,nd,early,len⟩,?_⟩
  · have := card_insert_le (t.1,x) (insert t A)
    have := card_insert_le t A
    change (insert (t.1,x) (insert t A)).card ≤ _
    omega
  rw [disjoint_insert_left,disjoint_insert_left]
  exact ⟨avoid _ _ first.1,avoid _ _ first.2.1,off⟩

end OnlineReachabilityPreservers.Detour.Interior
