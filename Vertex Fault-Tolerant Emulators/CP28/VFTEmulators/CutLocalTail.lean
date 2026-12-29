import VFTEmulators.CutLengthScreen
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d j : ℕ}
  (X : Input V) (f k b : ℕ) (base : PathCoins V d) (c : Slice V d j)

theorem cut_limits (l : List (Sym2 V)) (a : State V) :
    a.1 <+: (l.foldl (cut_move X f k b base c) a).1 ∧
    (l.foldl (cut_move X f k b base c) a).1.toFinset ⊆ a.1.toFinset ∪ l.toFinset := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons]
    obtain ⟨lo,hi⟩ := ih (cut_move X f k b base c a e)
    refine ⟨List.IsPrefix.trans ?_ lo,hi.trans ?_⟩ <;>
      unfold cut_move cut_step <;> dsimp only <;> split <;> simp

def cut_trials := cut_offer X f k b base c (fun _ _ _ => True)
def cut_m := (cut_finalState X f k b base c).1.toFinset.card

theorem cut_history {e : Sym2 V} (he : e ∈ X.G) (yes : ∃ F, cut_demand X f k b base c e F) :
    (cut_before X f k b base c e).1 ++ [e] <+: (cut_finalState X f k b base c).1 := by
  obtain ⟨r,eq,_⟩ := X.splitAt he
  have whole : cut_finalState X f k b base c =
      r.foldl (cut_move X f k b base c) (cut_move X f k b base c (cut_before X f k b base c e) e) := by
    simp [cut_finalState,eq,List.foldl_append,cut_before]
  rw [whole]
  apply List.IsPrefix.trans _ (cut_limits X f k b base c r _).1
  unfold cut_move cut_step
  dsimp only
  unfold cut_demand at yes
  rw [dite_eq_left yes]

theorem cut_atTrial {i : Idx V j} (h : i ∈ cut_trials X f k b base c) :
    i.1 ∈ X.G ∧ (∃ F, cut_demand X f k b base c i.1 F) ∧
    ∃ x y, x ≠ y ∧ completed b k ((cut_before X f k b base c i.1).1 ++ [i.1]) i.1 i.2.toList x y := by
  simpa only [cut_trials,cut_offer,mem_filter,mem_univ,true_and,and_true] using h

theorem cut_lastEdge {i : Idx V j} (h : i ∈ cut_trials X f k b base c) :
    i.1 ∈ X.G ∧ i.1 ∈ chainEdges i.2.toList ∧
    ∀ a ∈ chainEdges i.2.toList, X.rank a ≤ X.rank i.1 := by
  obtain ⟨he,_,_,_,_,p⟩ := cut_atTrial X f k b base c h
  refine ⟨he,p.2.2.2.1,?_⟩
  intro a ha
  have inc := inHistory _ p.2.2.2.2.1 _ ha
  rcases List.mem_append.mp inc with old|new
  · have l := (cut_limits X f k b base c (X.past i.1) ([],∅)).2 (List.mem_toFinset.mpr old)
    obtain ⟨_,_,_,_,earlier,_⟩ := X.splitAt he
    exact ((earlier a).mpr (by simpa using l)).le
  rw [List.mem_singleton.mp new]

theorem cut_count (hb : 0 < b) :
    (cut_trials X f k b base c).card ≤ 2*cut_m X f k b base c*b^j := by
  let g := (cut_finalState X f k b base c).1
  let key := fun i : Idx V j => i.2.toList
  have inc : Set.MapsTo key ↑(cut_trials X f k b base c) ↑((pool g b j).image (read g)) := by
    intro i hi
    obtain ⟨he,yes,_,_,_,p⟩ := cut_atTrial X f k b base c (i := i) hi
    exact represent hb (cut_history X f k b base c he yes) _ p.2.2.2.2.1 p.2.2.2.2.2
  have cut_inj : Set.InjOn key ↑(cut_trials X f k b base c) := by
    intro i hi a ha eq
    obtain ⟨he,hp,hq⟩ := cut_lastEdge X f k b base c hi
    obtain ⟨_,ap,aq⟩ := cut_lastEdge X f k b base c ha
    change i.2.toList = a.2.toList at eq
    rw [eq] at hp hq
    exact Prod.ext ((List.idxOf_inj (((ordered X.G X.W).2.2 _).mpr he)).mp
      (le_antisymm (aq _ hp) (hq _ ap))) (List.Vector.toList_injective eq)
  refine ((card_le_card_of_injOn key inc cut_inj).trans card_image_le).trans ?_
  simp only [pool,card_product,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_fin,cut_m,g]
  exact le_of_eq (by ring)

/-- Actual local walks of j+1 edges, at the printed d^(-j) probability. -/
theorem cut_shortcutTail (hd : 0 < d) {B : ℕ} (pos : 0 < b) (size : b ≤ B*d) (r : ℕ) :
    ∃ E : Finset (Slice V d j), 2^r*E.card ≤ Fintype.card (Slice V d j) ∧
      ∀ c ∉ E, (Bet.hits (cut_trials X f k b base) c).card ≤
        2*(2*cut_m X f k b base c*B^j+r) := by
  obtain ⟨E,h,tail⟩ := cut_high (j := j) X f k b base hd r
  refine ⟨E,h,fun a ha => tail a ha _ ((cut_count X f k b base a pos).trans ?_)⟩
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size j)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)
end
end VFTEmulators.Length
