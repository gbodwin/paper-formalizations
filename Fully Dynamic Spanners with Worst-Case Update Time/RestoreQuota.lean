import HandoffMaster
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def Single (R : Graph V) := ∀ ⦃u v⦄, (u,v) ∈ R → (v,u) ∉ R
def Good (d : ℕ) (G R : Graph V) := Single R ∧ Sub R G ∧ Degree R d
def Due (d : ℕ) (G R : Graph V) (u : V) := min d (nbr G u).card ≤ (nbr R u).card
def Paid (d : ℕ) (G R : Graph V) := Good d G R ∧ ∀ u, Due d G R u

def fill (d : ℕ) (G R : Graph V) (u : V) :=
  let free := nbr G u \ nbr R u
  if h : (nbr R u).card < d ∧ free.Nonempty then insert (u,free.min' h.2) R else R

theorem grows {R T : Graph V} (sub : R ⊆ T) (u : V) :
    (nbr R u).card ≤ (nbr T u).card :=
  card_le_card fun _ m => mem_nbr.mpr (Sub.of_subset sub (mem_nbr.mp m))

theorem pay {d : ℕ} {G R : Graph V} (g : Single G) (h : Good d G R) (u : V)
    (need : min d (nbr G u).card ≤ (nbr R u).card+1) :
    let T := fill d G R u
    Good d G T ∧ R ⊆ T ∧ edits R T ≤ 1 ∧ Due d G T u := by
  dsimp only [fill]
  split
  next test =>
    let v := (nbr G u \ nbr R u).min' test.2
    obtain ⟨inG,free⟩ := mem_sdiff.mp (show v ∈ nbr G u \ nbr R u from min'_mem ..)
    have e := mem_nbr.mp inG
    have ne : u ≠ v := by
      intro eq;rw [←eq] at e;rcases e with a|a <;> exact g a a
    have no : (v,u) ∉ R := fun m => free (mem_nbr.mpr (.inr m))
    have single : Single (insert (u,v) R) := by
      intro x y a b
      have f := h.1
      simp only [mem_insert,Prod.mk.injEq] at a b
      unfold Single at f
      grind
    have sub : Sub (insert (u,v) R) G := by
      intro x y a
      have f := h.2.1
      simp only [Adj,mem_insert,Prod.mk.injEq] at a
      unfold Sub Adj at f
      unfold Adj at *
      grind
    have low : (out R u).card < d := lt_of_le_of_lt
      (card_le_card (fun _ m => mem_nbr.mpr (.inl (mem_filter.mp m).2))) test.1
    refine ⟨⟨single,sub,out_add h.2.2 low⟩,subset_insert ..,?_,?_⟩
    · have z : insert (u,v) R \ R ⊆ {(u,v)} := by
        intro a b;exact mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp b).1).resolve_right
          (mem_sdiff.mp b).2)
      rw [edits,sdiff_eq_empty_iff_subset.mpr (subset_insert ..),card_empty,Nat.zero_add]
      exact (card_le_card z).trans (card_singleton _).le
    · have a : insert v (nbr R u) ⊆ nbr (insert (u,v) R) u := by
        intro x b
        rcases mem_insert.mp b with f|m
        · rw [f];exact mem_nbr.mpr (.inl (mem_insert_self ..))
        · exact mem_nbr.mpr (Sub.of_subset (subset_insert ..) (mem_nbr.mp m))
      have b := card_le_card a
      rw [card_insert_of_notMem free] at b
      exact need.trans b
  next test =>
    refine ⟨h,Subset.rfl,by simp [edits],?_⟩
    by_cases z : (nbr R u).card < d
    · have a : nbr G u ⊆ nbr R u := sdiff_eq_empty_iff_subset.mp
        (not_nonempty_iff_eq_empty.mp fun p => test ⟨z,p⟩)
      exact (min_le_right ..).trans (card_le_card a)
    · exact (min_le_left ..).trans (le_of_not_gt z)

theorem omitted_large {G R : Graph V} {u v : V} {d : ℕ} (h : Paid d G R)
    (e : Adj G u v) (no : ¬Adj R u v) : d < (nbr G u).card := by
  have lt : (nbr R u).card < (nbr G u).card := card_lt_card
    ⟨fun _ a => mem_nbr.mpr (h.1.2.1 (mem_nbr.mp a)),fun a => no (mem_nbr.mp (a (mem_nbr.mpr e)))⟩
  have b := h.2 u
  unfold Due at b;omega
end DynamicSpanners.Restore
