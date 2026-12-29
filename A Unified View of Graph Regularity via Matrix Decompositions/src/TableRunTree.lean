import TableRunCost
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic
variable {V : Type}

/-- The default vertex is reached only on an invalid empty input. -/
def splitTree (v : V) : ℕ → List V → Dynamic.Tree V
  | 0,xs => .leaf (xs.headD v)
  | h+1,xs =>
    if xs.length ≤ 2^h then splitTree v h xs
    else .fork (splitTree v h (xs.take (2^h))) (splitTree v h (xs.drop (2^h)))

def depth : Dynamic.Tree V → ℕ
  | .leaf _ => 0
  | .fork l r => max (depth l) (depth r) + 1

theorem depth_eq (t : Dynamic.Tree V) : depth t = height t := by
  induction t with
  | leaf v => rfl
  | fork l r ih jh => simp only [depth,height,ih,jh]

variable [DecidableEq V]
theorem split_ok (v : V) (h : ℕ) (xs : List V) (hn : xs.Nodup)
    (hp : 0 < xs.length) (hu : xs.length ≤ 2^h) :
    let t := splitTree v h xs
    Valid t ∧ nodes t = xs.toFinset ∧ height t ≤ h := by
  induction h generalizing xs with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by simp only [pow_zero] at hu; omega)
    simp [splitTree,Valid,nodes,height]
  | succ h ih =>
    rw [splitTree]
    split
    next yes =>
      obtain ⟨a,b,c⟩ := ih xs hn hp yes
      exact ⟨a,b,c.trans (Nat.le_succ _)⟩
    next no =>
      have n := List.nodup_append.mp ((List.take_append_drop (2^h) xs).symm ▸ hn :
        (xs.take (2^h) ++ xs.drop (2^h)).Nodup)
      have p : 0 < 2^h := by positivity
      rw [pow_succ] at hu
      obtain ⟨a,b,c⟩ := ih _ n.1 (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
      obtain ⟨e,f,g⟩ := ih _ n.2.1 (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      dsimp only
      refine ⟨⟨a,e,?_⟩,?_,Nat.succ_le_succ (max_le c g)⟩
      · rw [b,f]
        exact disjoint_left.mpr fun i h k =>
          n.2.2 i (List.mem_toFinset.mp h) i (List.mem_toFinset.mp k) rfl
      · rw [← labels_eq,labels,labels_eq,labels_eq,b,f,← List.toFinset_append,List.take_append_drop]

def allSides (xs : List V) := xs.sublists.map List.toFinset

theorem all_length (xs : List V) : (allSides xs).length = 2^xs.length := by
  simp [allSides]

theorem all_mem (xs : List V) (S : Finset V) (h : S ⊆ xs.toFinset) : S ∈ allSides xs := by
  refine List.mem_map.mpr ⟨xs.filter (fun v => decide (v ∈ S)),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext i
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (h hi),hi⟩⟩

variable [Fintype V]
def make (v : V) (xs : List V) := splitTree v (Nat.clog 2 xs.length) xs

theorem make_ok (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ) :
    let t := make v xs
    Valid t ∧ nodes t = univ ∧ height t ≤ Nat.clog 2 (Fintype.card V) := by
  have sz := List.toFinset_card_of_nodup hn
  rw [hu,card_univ] at sz
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
  simpa only [make,sz,hu] using split_ok v (Nat.clog 2 xs.length) xs hn (by omega)
    (Nat.le_pow_clog (by decide) xs.length)

end GraphRegularity.TableRun
