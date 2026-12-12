import OnlineReachabilityPreservers.FullEightLandingOrder
import OnlineReachabilityPreservers.FullSevenContiguousRepair
import OnlineReachabilityPreservers.HalfSixSparseGap

/-! Contiguous enclosures for one class of landing distances. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n L g m c : ℕ} {row : List (Fin n)} {f : Fin n → ℕ}

def LandingPack (row : List (Fin n)) (f : Fin n → ℕ) (W m c : ℕ) : Prop :=
  ∃ q, q*W ≤ c+2*m ∧ ∃ outer pieces : Fin q → List (Fin n),
    DisjointContiguousPieces (fun _ : Unit => row) outer (fun _ => ()) ∧
    (∀ j, (pieces j).Sublist (outer j)) ∧
    (∀ j, (pieces j).length ≤ W) ∧
    m ≤ 10 * ∑ j, (pieces j).length ∧ LandingSeparated row pieces f

theorem LandingPack.empty (row : List (Fin n)) (f : Fin n → ℕ) (W c : ℕ) :
    LandingPack row f W 0 c := by
  refine ⟨0,by simp,fun _ => [],fun _ => [],⟨fun i => Fin.elim0 i,?_⟩,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,by simp,?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

private theorem pack_by_grid {K : ℕ} (ss : row.Nodup) (S : Finset (Fin n))
    (on : S ⊆ row.toFinset) (share : m ≤ 10*S.card)
    (grid : ℕ → ℕ) (mono : Monotone grid) (range : ∀ x ∈ S, grid (row.idxOf x) < K)
    (fit : K*L ≤ c+2*m)
    (load : ∀ k, (S.filter fun x => grid (row.idxOf x) = k).card ≤ L)
    (separate : ∀ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, grid (row.idxOf u) = grid (row.idxOf x) →
      f x ≤ row.idxOf y → row.idxOf y ≤ f u → grid (row.idxOf u) = grid (row.idxOf y)) :
    LandingPack row f L m c := by
  let tag (x : Fin n) := grid (row.idxOf x)
  let outer (i : Fin K) := row.filter fun x => decide (tag x = i.val)
  let pieces (i : Fin K) := (outer i).filter fun x => decide (x ∈ S)
  have sub (i) : (pieces i).Sublist (outer i) := List.filter_sublist
  have below (i) : (pieces i).Sublist row := (sub i).trans List.filter_sublist
  have mem {i x} : x ∈ pieces i ↔ x ∈ S ∧ tag x = i.val := by
    simp only [pieces,outer,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨List.mem_toFinset.mp (on h.1),h.2⟩,h.1⟩⟩
  have len (i : Fin K) : (pieces i).length = (S.filter fun x => tag x = i.val).card := by
    rw [← List.toFinset_card_of_nodup ((below i).nodup ss)]
    congr 1
    ext x
    rw [List.mem_toFinset,mem,mem_filter]
  refine ⟨K,fit,outer,pieces,⟨?_,?_⟩,sub,fun i => (len i).trans_le (load _),?_,?_⟩
  · intro i
    exact index_filter_eq_interval_of_mono row tag i.val (fun _ _ _ _ h => mono h)
  · intro i j x ne _ one two
    simp only [outer,List.mem_filter,decide_eq_true_eq] at one two
    exact ne (Fin.ext (one.2.symm.trans two.2))
  · have total : (∑ i, (pieces i).length) = S.card := by
      simp_rw [len]
      have eq := card_eq_sum_card_fiberwise (s := S) (f := tag) (t := Finset.range K)
        (fun x hx => mem_range.mpr (range x hx))
      rw [Fin.sum_univ_eq_sum_range (fun k => (S.filter fun x => tag x = k).card) K]
      exact eq.symm
    rwa [total]
  · intro i j u x y v ne ux yv lo hi
    obtain ⟨hu,iu⟩ := mem.mp ux.1
    obtain ⟨hx,ix⟩ := mem.mp ux.2.1
    obtain ⟨hy,jy⟩ := mem.mp yv.1
    have lt := (listBefore_of_sublist (paths := fun _ : Fin K => row) ss (below j) yv).2.2
    exact ne (Fin.ext (iu.symm.trans ((separate u hu x hx y hy (iu.trans ix.symm)
      lo (lt.le.trans hi)).trans jy)))

theorem landing_same_block (ss : row.Nodup) (pos : 0 < L)
    (S : Finset (Fin n)) (on : S ⊆ row.toFinset)
    (same : ∀ x ∈ S, row.idxOf x/L = f x/L) :
    LandingPack row f L S.card (row.length+L) := by
  refine pack_by_grid (K := row.length/L+1) ss S on (by omega)
    (fun u => u/L) (fun _ _ h => Nat.div_le_div_right h)
    (fun _ _ => Nat.lt_succ_of_le (Nat.div_le_div_right List.idxOf_le_length)) ?_ ?_ ?_
  · rw [add_mul,one_mul]
    have := Nat.div_mul_le_self row.length L
    omega
  · intro k
    refine (card_le_card_of_injOn (fun x => row.idxOf x % L) (t := Finset.range L) ?_ ?_).trans
      (card_range L).le
    · exact fun x _ => mem_range.mpr (Nat.mod_lt _ pos)
    intro x hx y hy eq
    obtain ⟨sx,dx⟩ := mem_filter.mp hx
    obtain ⟨_,dy⟩ := mem_filter.mp hy
    apply (List.idxOf_inj (List.mem_toFinset.mp (on sx))).mp
    change row.idxOf x % L = row.idxOf y % L at eq
    exact (Nat.mod_add_div (row.idxOf x) L).symm.trans (by rw [eq,dx,← dy,Nat.mod_add_div])
  · intro u hu x hx y _ eq lo hi
    have low := Nat.div_le_div_right (c := L) lo
    have high := Nat.div_le_div_right (c := L) hi
    exact le_antisymm (eq.trans_le ((same x hx).trans_le low)) (high.trans_eq (same u hu).symm)

/-- For a dyadic distance g, pay one slot per coarse block plus
one per L selected incidences and a final rounding slot. -/
theorem landing_gap_block (ss : row.Nodup) (pos : 0 < L) (pg : 0 < g)
    (S : Finset (Fin n)) (on : S ⊆ row.toFinset)
    (band : ∀ x ∈ S, f x/L + g ≤ row.idxOf x/L ∧ row.idxOf x/L < f x/L + 2*g) :
    LandingPack row f L S.card ((row.length/L/g+1)*L) := by
  let a (x : Fin n) := row.idxOf x/L/g
  let b (x : Fin n) := f x/L/g
  let part (j : ℕ) := S.filter fun x => a x = b x + j
  have all : S ⊆ part 1 ∪ part 2 := by
    intro x hx
    rcases gap_quotient pg (band x hx).1 (band x hx).2 with eq|eq
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,eq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,eq⟩)
  have pick : ∃ k : ℕ, 0 < k ∧ S.card ≤ 2*(part k).card := by
    have := (card_le_card all).trans (card_union_le ..)
    by_cases h : S.card ≤ 2*(part 1).card
    · exact ⟨1,by decide,h⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨k,pk,large⟩ := pick
  let src (x : Fin n) : Fin (row.length/L/g+1) :=
    ⟨a x,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right List.idxOf_le_length))⟩
  let dst (x : Fin n) : Fin (row.length/L/g+1) :=
    ⟨a x-k,Nat.lt_succ_of_le ((Nat.sub_le ..).trans (Nat.le_of_lt_succ (src x).isLt))⟩
  obtain ⟨T,sub,keep,cut⟩ := exists_fifth_equal_or_cut (part k) src dst
  have shift (x) (hx : x ∈ T) : a x = b x + k := (mem_filter.mp (sub hx)).2
  have inside : T ⊆ S := sub.trans (filter_subset ..)
  obtain ⟨grid,mono,room,refineGrid,load⟩ := halfSix_compressed_grid row T (inside.trans on) pos g
  refine pack_by_grid (K := row.length/L/g+T.card/L+1) ss T (inside.trans on) (by omega)
    grid mono (fun x _ => Nat.lt_succ_of_le (room _ List.idxOf_le_length)) ?_ load ?_
  · rw [add_mul,add_mul,add_mul,one_mul]
    have := (Nat.div_mul_le_self T.card L).trans (card_le_card inside)
    omega
  · intro u hu x hx y hy eq lo hi
    have srcEq : a u = a x := refineGrid _ _ eq
    have low : b x ≤ a y := Nat.div_le_div_right (Nat.div_le_div_right lo)
    have high : a y ≤ b u := Nat.div_le_div_right (Nat.div_le_div_right hi)
    have := shift u hu
    have := shift x hx
    exfalso
    rcases cut with same|apart
    · have h : a x = a x-k := congrArg Fin.val (same x hx)
      omega
    exact apart y hy x hx (Fin.ext (show a y = a x-k by omega))

end OnlineReachabilityPreservers
