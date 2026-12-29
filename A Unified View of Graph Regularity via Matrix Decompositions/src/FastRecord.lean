import ApprovedRational
import Corollary20
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Fast
open Quad GraphRegularity.Dynamic
variable {V : Type} [Fintype V]
variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)

def shortLengths := (Icc 1 (Fintype.card V)).filter (fun r => (times A τ Q (certificate Q κ) r).Nonempty)
def initial : Option (Output V) :=
  let S := shortLengths A τ Q κ
  if hs : S.Nonempty then
    let r := S.min' hs
    have hr : (times A τ Q (certificate Q κ) r).Nonempty := (mem_filter.mp (S.min'_mem hs)).2
    let t := (times A τ Q (certificate Q κ) r).min' hr
    some (trial A τ Q (state A τ Q (certificate Q κ) r t) r)
  else none

variable [Nonempty V]
omit [Nonempty V] in
theorem in_short (r) : r ∈ shortLengths A τ Q κ ↔
    r ∈ lengths A τ Q (certificate Q κ) ∧ r ≤ Fintype.card V := by
  simp only [shortLengths,lengths,mem_filter,mem_Icc]
  have hn : Fintype.card V ≤ Fintype.card V^2 := Nat.le_self_pow (by decide) _
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨⟨a,b.trans hn⟩,c⟩,b⟩,fun ⟨⟨⟨a,_⟩,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem fast_record (ht : 0 < τ) :
    match initial A τ Q κ with
    | some D => D = decompose Q κ A τ ∧ D.len ≤ Fintype.card V ∧ D.Bounded τ
    | none => Fintype.card V < (decompose Q κ A τ).len ∨ Fintype.card V = 1 := by
  let c := certificate Q κ
  by_cases hh : (lengths A τ Q c).Nonempty
  · obtain ⟨i,j,hi,hj,li,lj,eq⟩ := first A τ Q c hh
    unfold initial decompose
    dsimp only
    rw [eq]
    by_cases hs : (shortLengths A τ Q κ).Nonempty
    · rw [dite_eq_left hs]
      let S := shortLengths A τ Q κ
      let r := S.min' hs
      have hr := (in_short A τ Q κ r).mp (S.min'_mem hs)
      have ir : i = r := le_antisymm (li r hr.1) (S.min'_le i
        ((in_short A τ Q κ i).mpr ⟨hi,(li r hr.1).trans hr.2⟩))
      subst i
      let T := times A τ Q c r
      have tm : T.Nonempty := ⟨j,hj⟩
      have jt : j = T.min' tm := le_antisymm (lj _ (T.min'_mem tm)) (T.min'_le _ hj)
      subst j
      exact ⟨rfl,hr.2,trial_mass A τ Q (state_prob A τ Q c r _) r ht⟩
    · rw [dite_eq_right hs]
      exact Or.inl (lt_of_not_ge fun le => hs ⟨i,(in_short A τ Q κ i).mpr ⟨hi,le⟩⟩)
  · have h : ¬(shortLengths A τ Q κ).Nonempty := fun ⟨r,hr⟩ =>
      hh ⟨r,((in_short A τ Q κ r).mp hr).1⟩
    unfold initial decompose search
    dsimp only
    rw [dite_eq_right h,dite_eq_right hh]
    change Fintype.card V < Fintype.card (V × V) ∨ Fintype.card V = 1
    rw [Fintype.card_prod]
    have p := Fintype.card_pos (α := V)
    by_cases e : Fintype.card V = 1
    · exact Or.inr e
    exact Or.inl (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < Fintype.card V by omega) p)

def table (D : Output V) (u : Dynamic.Tree V) :=
  candidates (resolution D.len (height (tree V))) u D.e D.mask

def run (ok : ℕ → Prop) (b : Bool) :=
  match initial A τ Q κ with
  | some D => bestSide A (table D (tree V)) ok b
  | none => bestSide A univ ok b

omit [Nonempty V] in
theorem exact_best (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := bestSide A univ ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) := by
  let U := (univ : Finset (Finset V)).filter fun X => ok X.card
  have hm : S ∈ U := mem_filter.mpr ⟨mem_univ _,hs⟩
  have hn : U.Nonempty := ⟨S,hm⟩
  have hb := (U.exists_max_image (fun X => signed b (Dynamic.score A X)) hn).choose_spec
  unfold bestSide
  dsimp only
  rw [dite_eq_left hn]
  exact ⟨(mem_filter.mp hb.1).2,hb.2 _ hm⟩

theorem works (ht : 0 < τ) (hq : Oracle.Guarantee Q κ) (ok : ℕ → Prop) (b : Bool)
    (S : Finset V) (hs : ok S.card) :
    let T := run A τ Q κ ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + (4*κ+1)*τ := by
  have hr := fast_record A τ Q κ ht
  unfold run
  cases h : initial A τ Q κ <;> rw [h] at hr
  · have ans := exact_best A ok b S hs
    exact ⟨ans.1,ans.2.trans (le_add_of_nonneg_right (by positivity))⟩
  · rename_i D
    have hr' : D = decompose Q κ A τ := hr.1
    have data := Quad.output A ht hq
    rw [← hr'] at data
    have hc (i : Fin D.len) : |D.coef i| * (part D.e D.mask univ (i,true) *
        part D.e D.mask univ (i,false)) ≤ τ := by
      rw [← mul_assoc]
      exact hr.2.2 i
    have hprec : 2 * D.len * (height (tree V) : ℝ) * τ ≤
        resolution D.len (height (tree V)) * τ := by
      unfold resolution; push_cast; linarith only [ht]
    have tree_ok := (balanced (V := V)).choose_spec
    have opt := optimize A data.1 (tree V) tree_ok.2.1 tree_ok.1 D.mask D.coef D.F
      (fun _ => rfl) (by unfold resolution; omega) hprec hc data.2.2.2.2.1 ok b S hs
    rw [show 2*((κ:ℝ)*(2*τ))+τ = (4*κ+1)*τ by ring] at opt
    exact opt

end GraphRegularity.Algorithmic.Fast
