import Notes.Equal

/-! Consecutive disjoint chunks from a deterministic linear order. -/
namespace Balanced
open Notes Finset
variable {α : Type} [LinearOrder α]

def pieces (d : ℕ) : ℕ → List α → Parts α
  | 0, _ => ∅
  | k+1, xs => insert (xs.take d).toFinset (pieces d k (xs.drop d))

def blocks (d : ℕ) (U : Finset α) := pieces d (U.card/d) (U.sort (· ≤ ·))
def tailSet (d : ℕ) (U : Finset α) :=
  ((U.sort (· ≤ ·)).drop (U.card/d*d)).toFinset

theorem local_spec {d : ℕ} (hd : 0 < d) (k : ℕ) (l : List α) (hn : l.Nodup)
    (hlen : k*d ≤ l.length) :
    Proper (pieces d k l) ∧ Uniform (pieces d k l) d ∧
    (pieces d k l).card = k ∧
    (∀ W ∈ pieces d k l, ∀ x ∈ W, x ∈ l) ∧
    ∀ x, x ∈ l ∧ (∀ W ∈ pieces d k l, x ∉ W) ↔ x ∈ l.drop (k*d) := by
  induction k generalizing l with
  | zero => simp [pieces,Proper,Separated,Uniform]
  | succ k ih =>
    rw [Nat.succ_mul] at hlen
    have hs := List.take_append_drop d l
    have hf := List.nodup_append.mp (hs.symm ▸ hn : (l.take d ++ l.drop d).Nodup)
    obtain ⟨hp,hu,hc,hm,he⟩ := ih (l.drop d) hf.2.1 (by rw [List.length_drop]; omega)
    let S := (l.take d).toFinset
    have hS : S.card = d := by
      unfold S
      rw [List.toFinset_card_of_nodup hf.1,List.length_take, min_eq_left (by omega)]
    have ne : S.Nonempty := card_pos.mp (hS.symm ▸ hd)
    have dis (W : Finset α) (hW : W ∈ pieces d k (l.drop d)) : Disjoint S W := by
      exact disjoint_left.mpr fun x hx hy =>
        hf.2.2 x (List.mem_toFinset.mp hx) x (hm W hW x hy) rfl
    have fresh : S ∉ pieces d k (l.drop d) := by
      obtain ⟨x,hx⟩ := ne
      exact fun h => disjoint_left.mp (dis S h) hx hx
    rw [pieces]
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    · rw [Separated,coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨hp.1,fun W hW _ => dis W hW⟩
    · intro W hW
      rcases mem_insert.mp hW with rfl | h
      · exact ne
      · exact hp.2 W h
    · intro W hW
      rcases mem_insert.mp hW with rfl | h
      · exact hS
      · exact hu W h
    · rw [card_insert_of_notMem fresh,hc]
    · intro W hW x hx
      rcases mem_insert.mp hW with rfl | h
      · exact List.mem_of_mem_take (List.mem_toFinset.mp hx)
      · exact List.mem_of_mem_drop (hm W h x hx)
    · intro x
      rw [Nat.succ_mul,Nat.add_comm (k*d),← List.drop_drop,← he]
      constructor
      · rintro ⟨hx,ha⟩
        have hx' := List.mem_append.mp (show x ∈ l.take d ++ l.drop d by rw [hs]; exact hx)
        exact ⟨hx'.resolve_left fun ht => ha _ (mem_insert_self ..) (List.mem_toFinset.mpr ht),
          fun W hw => ha W (mem_insert_of_mem hw)⟩
      · rintro ⟨hx,ha⟩
        refine ⟨List.mem_of_mem_drop hx,?_⟩
        intro W hw
        rcases mem_insert.mp hw with rfl | hw
        · exact fun hx' => hf.2.2 x (List.mem_toFinset.mp hx') x hx rfl
        · exact ha W hw

theorem block_spec {d : ℕ} (hd : 0 < d) (U : Finset α) :
    Proper (blocks d U) ∧ Uniform (blocks d U) d ∧ (blocks d U).card = U.card/d ∧
    (∀ W ∈ blocks d U, W ⊆ U) ∧
    ∀ x, x ∈ U ∧ (∀ W ∈ blocks d U, x ∉ W) ↔ x ∈ tailSet d U := by
  obtain ⟨hp,hu,hc,hm,he⟩ := local_spec hd (U.card/d) (U.sort (· ≤ ·))
    (sort_nodup _ _) (by rw [length_sort]; exact Nat.div_mul_le_self _ _)
  refine ⟨hp,hu,hc,fun W hw x hx => ?_,fun x => ?_⟩
  · simpa using hm W hw x hx
  · simpa [blocks,tailSet] using he x

theorem tail_card (d : ℕ) (U : Finset α) : (tailSet d U).card = U.card % d := by
  have h := sort_nodup U (· ≤ ·)
  have hn := (List.drop_sublist (U.card/d*d) (U.sort (· ≤ ·))).nodup h
  unfold tailSet
  rw [List.toFinset_card_of_nodup hn,List.length_drop,length_sort,Nat.mul_comm]
  have := Nat.div_add_mod U.card d
  omega

def pack (d : ℕ) (P : Parts α) := P.biUnion (blocks d)
def spare (d : ℕ) (P : Parts α) := P.biUnion (tailSet d)

theorem pack_spec {d : ℕ} (hd : 0 < d) {P : Parts α} (hp : Partition P) :
    Proper (pack d P) ∧ Uniform (pack d P) d ∧ Refines (pack d P) P ∧
    (pack d P).card = ∑ U ∈ P, U.card/d := by
  have away (U : Finset α) (hu : U ∈ P) (T : Finset α) (ht : T ∈ P) (hne : U ≠ T)
      (W : Finset α) (hw : W ∈ blocks d U) (Y : Finset α) (hy : Y ∈ blocks d T) :
      Disjoint W Y := Disjoint.mono ((block_spec hd U).2.2.2.1 W hw)
        ((block_spec hd T).2.2.2.1 Y hy) (hp.1.1 hu ht hne)
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro W hw Y hy hne
    obtain ⟨U,hu,hw⟩ := mem_biUnion.mp hw
    obtain ⟨T,ht,hy⟩ := mem_biUnion.mp hy
    by_cases he : U = T
    · subst T
      exact (block_spec hd U).1.1 hw hy hne
    exact away U hu T ht he W hw Y hy
  · intro W hw
    obtain ⟨U,_,hw⟩ := mem_biUnion.mp hw
    exact (block_spec hd U).1.2 W hw
  · intro W hw
    obtain ⟨U,_,hw⟩ := mem_biUnion.mp hw
    exact (block_spec hd U).2.1 W hw
  · intro W hw
    obtain ⟨U,hu,hw⟩ := mem_biUnion.mp hw
    exact ⟨U,hu,(block_spec hd U).2.2.2.1 W hw⟩
  · unfold pack
    rw [card_biUnion]
    · exact sum_congr rfl fun U _ => (block_spec hd U).2.2.1
    · intro U hu T ht hne
      apply disjoint_left.mpr
      intro W hw hy
      obtain ⟨x,hx⟩ := (block_spec hd U).1.2 W hw
      exact disjoint_left.mp (away U hu T ht hne W hw W hy) hx hx
end Balanced
