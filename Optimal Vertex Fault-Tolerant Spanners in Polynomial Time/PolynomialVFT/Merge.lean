import PolynomialVFT.Accounting

namespace PolynomialVFT
variable {I : Type} [LinearOrder I]

/-- Each nontrivial step charges one three-way key comparison. -/
def common : ℕ → List I → List I → List I × ℕ
  | 0, _, _ => ([],0)
  | _+1, [], _ => ([],0)
  | _+1, _, [] => ([],0)
  | n+1, a::l, b::r =>
    if a < b then
      let z := common n l (b::r)
      (z.1,z.2+1)
    else if b < a then
      let z := common n (a::l) r
      (z.1,z.2+1)
    else
      let z := common n l r
      (a::z.1,z.2+1)

theorem common_spec (n : ℕ) (l r : List I)
    (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·)) (hf : l.length+r.length ≤ n) :
    (common n l r).2 ≤ n ∧ (common n l r).1.Nodup ∧
      ∀ i, i ∈ (common n l r).1 ↔ i ∈ l ∧ i ∈ r := by
  induction n generalizing l r with
  | zero => simp at hf; simp [common,hf]
  | succ n ih =>
    cases l with
    | nil => simp [common]
    | cons a l =>
      cases r with
      | nil => simp [common]
      | cons b r =>
        obtain ⟨ha,hl'⟩ := List.pairwise_cons.mp hl
        obtain ⟨hb,hr'⟩ := List.pairwise_cons.mp hr
        simp only [List.length_cons] at hf
        rw [common]
        split
        · rename_i h
          obtain ⟨hn,hd,hm⟩ := ih l (b::r) hl' hr (by simp only [List.length_cons]; omega)
          refine ⟨Nat.succ_le_succ hn,hd,fun i => ?_⟩
          rw [hm,List.mem_cons (a := i) (b := a)]
          have hx : a ∉ b::r := by
            simp only [List.mem_cons,not_or]
            exact ⟨h.ne,fun hh => (h.trans (hb a hh)).false⟩
          grind
        · rename_i h
          split
          · rename_i h'
            obtain ⟨hn,hd,hm⟩ := ih (a::l) r hl hr' (by simp only [List.length_cons]; omega)
            refine ⟨Nat.succ_le_succ hn,hd,fun i => ?_⟩
            rw [hm,List.mem_cons (a := i) (b := b)]
            have hx : b ∉ a::l := by
              simp only [List.mem_cons,not_or]
              exact ⟨h'.ne,fun hh => (h'.trans (ha b hh)).false⟩
            grind
          · rename_i h'
            have he := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
            subst b
            obtain ⟨hn,hd,hm⟩ := ih l r hl' hr' (by omega)
            refine ⟨Nat.succ_le_succ hn,List.nodup_cons.mpr ⟨?_,hd⟩,fun i => ?_⟩
            · exact fun hh => (ha a ((hm a).mp hh).1).false
            · simp only [List.mem_cons,hm]
              tauto
end PolynomialVFT
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

namespace Oracle
variable {I : Type} [LinearOrder I] [Fintype I] (S : I → Finset V)

def incidences (x : V) : List I := (univ.filter fun i => x ∈ S i).sort

def contacts (e : Sym2 V) : List I × ℕ :=
  let l := incidences S (ends e).1
  let r := incidences S (ends e).2
  common (l.length+r.length) l r

theorem incidences_len (x : V) : (incidences S x).length = co S {x} := by
  simp only [incidences,length_sort,co,count,singleton_subset_iff]

theorem contacts_spec (e : Sym2 V) :
    (contacts S e).2 ≤ co S {(ends e).1} + co S {(ends e).2} ∧
      (contacts S e).1.Nodup ∧ ∀ i, i ∈ (contacts S e).1 ↔ e.toFinset ⊆ S i := by
  have hs (x) : (incidences S x).Pairwise (· < ·) :=
    by
      unfold incidences
      apply List.sortedLT_iff_pairwise.mp
      convert sortedLT_sort (univ.filter fun i => x ∈ S i) using 1
      congr!
  rw [← incidences_len,← incidences_len]
  obtain ⟨hn,hd,hm⟩ := common_spec _ _ _ (hs (ends e).1) (hs (ends e).2) le_rfl
  refine ⟨hn,hd,fun i => ?_⟩
  unfold contacts
  dsimp only
  rw [hm]
  have he := congrArg Sym2.toFinset (label e)
  rw [← he,Sym2.toFinset_mk_eq]
  simp [incidences,insert_subset_iff]

theorem exact_contacts (e : Sym2 V) :
    (contacts S e).1.toFinset = univ.filter (fun i => e.toFinset ⊆ S i) := by
  ext i
  simp [(contacts_spec S e).2.2]

theorem contacts_len (e : Sym2 V) : (contacts S e).1.length = hits S e := by
  rw [← List.toFinset_card_of_nodup (contacts_spec S e).2.1,exact_contacts]
  unfold hits count; congr 1; ext; simp

theorem contacts_cost (e : Sym2 V) :
    (contacts S e).2 + (contacts S e).1.length ≤ scans S e := by
  rw [contacts_len]
  exact Nat.add_le_add_right (contacts_spec S e).1 _

variable (o : Oracle V)

theorem list_query (t d : ℕ) (z : I → o.State) (e : Sym2 V) :
    o.test S t d z e ↔ (contacts S e).1.length ≤ d *
      ((contacts S e).1.filter fun i => !o.ask (z i) ((ends e).1,0) ((ends e).2,t)).length := by
  rw [contacts_len,← List.toFinset_card_of_nodup
    (List.Nodup.filter _ (contacts_spec S e).2.1),List.toFinset_filter,exact_contacts,
    filter_filter]
  simp [test,count]

theorem untouched (t : ℕ) (z : I → o.State) (e : Sym2 V) {i : I}
    (hi : i ∉ (contacts S e).1) :
    o.update (S i) t (z i) e = z i := by
  rw [(contacts_spec S e).2.2] at hi
  simp [update,additions,hi,addBatch]
end Oracle
end PolynomialVFT
