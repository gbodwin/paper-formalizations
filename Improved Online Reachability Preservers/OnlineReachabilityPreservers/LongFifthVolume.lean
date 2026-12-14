import OnlineReachabilityPreservers.LongFifthTree

/-! The two inner rounds trim whole long paths. Only the outer
round pays for separate blocks on those paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth
open Finset Detour OrderedExpansion AllCrossings Slender
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L T : ℕ} {src kept : Fin p → List (Fin n)}

theorem volume (ss : ∀ i, (src i).Nodup) (base : NarrowBudget.Support src kept (h+5))
    (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h)
    (pos : 0 < L)
    (big : 2*((eligible src W).card*L+n*D) + slots src W*T + n*D < ∑ i, (kept i).length) :
    D*T*D*L*D ≤ (eligible src W).card := by
  classical
  let A := ∑ i, (kept i).length
  let q := (eligible src W).card
  let Q := eligible src W
  let F (i : Q) := kept i
  have mass : A = ∑ i, (F i).length := by
    unfold A
    rw [← sum_subtype Q (fun _ => Iff.rfl) (fun i => (kept i).length)]
    exact (sum_subset (subset_univ Q) fun i _ no =>
      List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr
        fun x m => no (supply.long sub m))).symm
  have nd (i : Q) : (F i).Nodup := (sub _).nodup (ss _)
  have extend {out : Q → List (Fin n)} (incl : ∀ i, (out i).Sublist (F i))
      (P : Fin p → Fin n → Prop) (all : ∀ i x, x ∈ out i → P i x) :=
    advance out (fun i => (incl i).nodup (nd i)) (fun i => i.val) (fun _ _ e => e)
      (fun {_ _ _} e _ _ => Subtype.ext e) (Before kept)
      (fun {j _ _} step => listBefore_of_sublist (paths := F) (cut := out) (nd j) (incl j) step) P all D L
  obtain ⟨mid,part,first,one⟩ := extend (out := F) (fun _ => .refl _) (fun _ _ => True) (by simp)
  obtain ⟨out,inside,second,two⟩ := extend part _ one
  have low : A - 2*(q*L+n*D) ≤ ∑ i, (out i).length := by
    rw [Fintype.card_coe] at first second
    have size : Q.card = q := rfl
    rw [size] at first second
    omega
  have under i := (inside i).trans (part i)
  choose good size next using fun i : Q => trim sub supply i (out i).toFinset
    (fun _ m => (under i).subset (List.mem_toFinset.mp m)) T
  have total : (∑ i, (out i).length) ≤ (∑ x, (occurrences good x).card) + slots src W*T := by
    rw [sum_occurrences]
    change _ ≤ _ + (∑ i ∈ Q, (src i).length/W)*T
    rw [sum_subtype Q (fun _ => Iff.rfl) (fun i => (src i).length/W),sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      rw [← List.toFinset_card_of_nodup ((under i).nodup (nd i))]
      exact size i
  obtain ⟨x,hx⟩ : ∃ x, D ≤ (occurrences good x).card := by
    by_contra! no
    have upper : (∑ x, (occurrences good x).card) ≤ n*D :=
      (sum_le_sum (s := univ) fun x _ => (no x).le).trans_eq (by simp)
    change 2*(q*L+n*D) + slots src W*T + n*D < A at big
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(occurrences good x)) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hx)
  let i : Fin D ↪ Fin p := ⟨fun d => (g d).val.val, fun _ _ e =>
    g.injective (Subtype.ext (Subtype.ext e))⟩
  apply tree base sub supply pos x i
  intro r
  obtain ⟨f,hf⟩ := next (g r).val x (mem_occurrences.mp (g r).property)
  exact ⟨f,fun t => ⟨(hf t).1,two _ _ (List.mem_toFinset.mp (hf t).2)⟩⟩

end OnlineReachabilityPreservers.LongFifth
