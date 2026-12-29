import Unlayered.Best
namespace Unlayered.Preserver
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {x y : V} {E : Finset (Sym2 V)}

/-- A new edge can use either a previously unseen tail vertex or
one previously stored geodesic. Neither resource can be used twice. -/
theorem budget {p : G.Walk x y} (h : Best E p) (U : Finset V) (F : Finset (Finset V))
    (hf : ∀ S ∈ F, Covers G E S)
    (hu : ∀ v ∈ p.support, v ∈ U → ∃ S ∈ F, v ∈ S) :
    price E p ≤ (p.support.toFinset \ U).card + F.card := by
  induction p generalizing F with
  | nil => simp [price]
  | @cons x y z e p ih =>
    have hl : p.support.toFinset \ U ⊆ (Walk.cons e p).support.toFinset \ U :=
      sdiff_subset_sdiff (by rw [Walk.support_cons,List.toFinset_cons]; exact subset_insert ..)
        (subset_refl _)
    have hm := card_le_card hl
    have ht (v : V) (hv : v ∈ p.support) := hu v (by simp [hv])
    rw [price_cons]
    by_cases he : s(x,y) ∈ E
    · rw [ite_eq_left he,add_zero]
      exact (ih (suffix h) F hf ht).trans (Nat.add_le_add_right hm _)
    rw [ite_eq_right he]
    by_cases hx : x ∈ U
    · obtain ⟨S,hS,hxS⟩ := hu x (by simp) hx
      have hu' : ∀ v ∈ p.support, v ∈ U → ∃ T ∈ F.erase S, v ∈ T := by
        intro v hv hv'
        obtain ⟨T,hT,hvT⟩ := ht v hv hv'
        refine ⟨T,mem_erase.mpr ⟨?_,hT⟩,hvT⟩
        rintro rfl
        exact cannot_revisit h he hv (hf _ hS x hxS v hvT)
      have h' := ih (suffix h) _ (fun _ ha => hf _ (mem_erase.mp ha).2) hu'
      have := card_erase_add_one hS
      omega
    · have hn : x ∉ p.support := by
        intro hx'
        exact cannot_revisit h he hx' (fun _ => ⟨.nil,by simp,by simp [price]⟩)
      have h' := ih (suffix h) F hf ht
      have hs : p.support.toFinset \ U ⊂ (Walk.cons e p).support.toFinset \ U :=
        ⟨hl,fun h' => (show x ∉ p.support.toFinset \ U by simp [hn]) (h' (by simp [hx]))⟩
      have hh := card_lt_card hs
      omega

structure State (G : SimpleGraph V) (P : Finset (V × V)) where
  E : Finset (Sym2 V)
  U : Finset V
  F : Finset (Finset V)
  valid : ∀ e ∈ E, e ∈ G.edgeSet
  kept : ∀ p ∈ P, Kept G E p.1 p.2
  geodesics : ∀ S ∈ F, Covers G E S
  cover : ∀ v ∈ U, ∃ S ∈ F, v ∈ S
  small : F.card ≤ P.card
  size : E.card ≤ U.card + P.card^2

theorem construct (G : SimpleGraph V) (P : Finset (V × V)) : Nonempty (State G P) := by
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨⟨∅,∅,∅,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
  | @insert a P ha ih =>
    obtain ⟨R⟩ := ih
    have hc := card_insert_of_notMem ha
    by_cases h : G.Reachable a.1 a.2
    · obtain ⟨p,hp⟩ := select R.E h
      let F := R.E ∪ p.edges.toFinset
      have he : R.E ⊆ F := subset_union_left
      have hf : price F p = 0 := free.mpr fun _ hm =>
        mem_union_right _ (List.mem_toFinset.mpr hm)
      refine ⟨⟨F,R.U ∪ p.support.toFinset,insert p.support.toFinset R.F,?_,?_,?_,?_,?_,?_⟩⟩
      · intro e hv
        exact (mem_union.mp hv).elim (R.valid e) (fun hg =>
          p.edges_subset_edgeSet (List.mem_toFinset.mp hg))
      · intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · exact fun q => ⟨p,(hp q).1,hf⟩
        · exact kept_mono (R.kept b hb) he
      · intro S hS
        rcases mem_insert.mp hS with rfl|hS
        · exact covers_support hp hf
        · exact fun x hx y hy => kept_mono (R.geodesics S hS x hx y hy) he
      · intro v hv
        rcases mem_union.mp hv with hv|hv
        · obtain ⟨S,hS,hs⟩ := R.cover v hv
          exact ⟨S,mem_insert_of_mem hS,hs⟩
        · exact ⟨_,mem_insert_self ..,hv⟩
      · rw [hc]
        exact (card_insert_le ..).trans (Nat.add_le_add_right R.small _)
      · have h₁ := budget hp R.U R.F R.geodesics (fun v _ => R.cover v)
        have h₂ : F.card ≤ R.E.card + price R.E p := enlarge R.E p
        have h₃ := card_union_add_card_inter p.support.toFinset R.U
        have h₄ := card_sdiff_add_card_inter p.support.toFinset R.U
        rw [hc,union_comm]
        linarith only [R.small,R.size,h₁,h₂,h₃,h₄,Nat.zero_le P.card]
    · refine ⟨⟨R.E,R.U,R.F,R.valid,?_,R.geodesics,R.cover,R.small.trans (by omega),
        R.size.trans (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _)⟩⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact fun p => (h p.reachable).elim
      · exact R.kept b hb
end
end Unlayered.Preserver
