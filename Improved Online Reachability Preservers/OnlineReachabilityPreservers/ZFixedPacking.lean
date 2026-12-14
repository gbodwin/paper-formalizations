import OnlineReachabilityPreservers.ZFixedChoice
import OnlineReachabilityPreservers.FanPacking

/-! The packing test ignores all short returns. A longer return can
also be ignored if some short return uses only its own path labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Detour Comparison OnlineReachabilityPreservers.Span
variable {n p W r k b M C : ℕ} {rows : Family n p}
  {S T : Fin p → Finset (Fin n)} {i : Fin p} {x : Fin n}

def Uses (rows : Family n p) (W : ℕ) (i : Fin p) (x : Fin n) (a : List (Fin p)) : Prop :=
  ∃ y, Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x

def Long (rows : Family n p) (W r k : ℕ) (S : Fin p → Finset (Fin n))
    (i : Fin p) (x : Fin n) (a : List (Fin p)) : Prop :=
  Uses rows W i x a ∧ r < a.length ∧ a.length ≤ k-4 ∧
    (∀ j ∈ a, (S j).Nonempty) ∧
    ¬ ∃ c, Uses rows W i x c ∧ c.length ≤ r ∧ ∀ j ∈ c, j ∈ a

def Packing (rows : Family n p) (W r k b : ℕ) (S : Fin p → Finset (Fin n)) : Prop :=
  ∀ i x, x ∈ S i → ¬ ∃ g : Fin (b+1) → List (Fin p),
    (∀ l, Long rows W r k S i x (g l)) ∧
    ∀ l m, l ≠ m → Disjoint (g l).toFinset (g m).toFinset

theorem cover (pack : Packing rows W r k b S) (i : Fin p) (x : Fin n) :
    ∃ F : Finset (Fin p), i ∉ F ∧ F.card ≤ (k-4)*b ∧
      (x ∈ S i → ∀ a, Long rows W r k S i x a → ∃ j ∈ a, j ∈ F) := by
  by_cases hit : x ∈ S i
  · by_contra none
    apply pack i x hit
    refine greedy_rows (k-4) List.toFinset (Long rows W r k S i x)
      (fun a h => (List.toFinset_card_le a).trans h.2.2.1) ?_ _ le_rfl
    intro F size
    by_contra miss
    apply none
    refine ⟨F.erase i,by simp,(card_le_card (erase_subset ..)).trans size,
      fun _ a use => ?_⟩
    obtain ⟨_,_,_,off,_⟩ := use.1
    by_contra invalid
    apply miss
    refine ⟨a,use,disjoint_left.mpr ?_⟩
    intro j hj hj'
    have m := List.mem_toFinset.mp hj
    exact invalid ⟨j,m,mem_erase.mpr ⟨fun e => off (e ▸ m),hj'⟩⟩
  exact ⟨∅,by simp,by simp,fun h => (hit h).elim⟩

def width (k b : ℕ) := (k-4)*b+1

theorem isolate (pack : Packing rows W r k b S) (sub : ∀ i, T i ⊆ S i)
    (share : M ≤ C * ∑ i, (T i).card) (quiet : Quiet rows W r T) :
    ∃ A, (∀ i, A i ⊆ T i) ∧ M ≤ C * (4*width k b) * ∑ i, (A i).card ∧
      Quiet rows W (k-4) A := by
  choose bad off size hit using cover pack
  obtain ⟨kept,inside,pay,cut⟩ := cut_incidence Prod.fst (fun i => (T i).nodup_toList)
    (by unfold width; omega : 0 < width k b) (fun e => bad e.1 e.2)
    (fun e => off _ _) (fun e => (size e.1 e.2).trans (Nat.le_succ _))
  let A i := (kept i).toFinset
  have here (i) : A i ⊆ T i := fun _ m => mem_toList.mp ((inside i).subset (List.mem_toFinset.mp m))
  refine ⟨A,here,?_,?_⟩
  · simp only [length_toList] at pay
    simp only [A,List.toFinset_card_of_nodup ((inside _).nodup (nodup_toList _))]
    rw [mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ pay)
  intro i x hx cross
  obtain ⟨y,a,route,nd,avoid,len,on,lt,live⟩ := cross
  have small : ¬ ∃ c, Uses rows W i x c ∧ c.length ≤ r ∧ ∀ j ∈ c, j ∈ a := by
    rintro ⟨c,⟨z,path,simple,omitI,loc,below⟩,bound,labels⟩
    exact quiet i x (here i hx)
      ⟨z,c,path,simple,omitI,bound,loc,below,fun j m => (live j (labels j m)).mono (here j)⟩
  have uses : Uses rows W i x a := ⟨y,route,nd,avoid,on,lt⟩
  have longer : r < a.length := lt_of_not_ge fun le => small ⟨a,uses,le,fun _ m => m⟩
  obtain ⟨j,m,conflict⟩ := hit i x (sub i (here i hx)) a
    ⟨uses,longer,len,fun j m => (live j m).mono ((here j).trans (sub j)),small⟩
  obtain ⟨v,hv⟩ := live j m
  exact cut i x (List.mem_toFinset.mp hx) j v (List.mem_toFinset.mp hv) conflict

end OnlineReachabilityPreservers.FixedReturn
