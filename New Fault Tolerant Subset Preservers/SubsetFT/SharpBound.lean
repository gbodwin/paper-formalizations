import SubsetFT.LocalPack
namespace SubsetFT.Sharp
open Rect Directed
variable {n D m a b : Nat}

theorem rounding (hn : 0 < n) : ∃ D, 0 < D ∧ n ≤ D*D*D ∧ D^3 ≤ 8*n := by
  let d := cutoff n n n
  have lim := cutoff_spec n n n
  have small : d^3 ≤ n := Nat.le_of_mul_le_mul_left lim.2.1 hn
  have pos : 1 ≤ d := lim.2.2 1 hn (by simpa using Nat.mul_le_mul_left n hn)
  have low : n ≤ (d+1)^3 := by
    apply Nat.le_of_not_gt
    intro h
    have le : d+1 ≤ n := by
      have c : (d+1)^1 ≤ (d+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      rw [Nat.pow_one] at c
      omega
    have : d+1 ≤ d := lim.2.2 _ le (Nat.mul_le_mul_left n (Nat.le_of_lt h))
    omega
  refine ⟨d+1,Nat.succ_pos _,by simpa [Nat.pow_succ] using low,?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (show d+1 ≤ 2*d by omega) 3)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left 8 small

theorem estimate (pd : 0 < D) (lo : n ≤ D*D*D) (hi : D^3 ≤ 8*n)
    (long : a*(D*D) ≤ n*(2*n))
    (short : b*D ≤ n*D*D + 2*(n*(2*(3*(D*D+1))+1)))
    (total : m ≤ a+b+5*n) :
    m^3 ≤ 68^3*n^4 := by
  have nD : n ≤ n*D := by simpa using Nat.mul_le_mul_left n (show 1 ≤ D from pd)
  have nDD : n*D ≤ n*D*D := by simpa using Nat.mul_le_mul_left (n*D) (show 1 ≤ D from pd)
  have a' : a ≤ 2*(n*D) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pd pd)
    apply Nat.le_trans long
    apply Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 lo))
    apply Nat.le_of_eq; ac_rfl
  have b' : b ≤ 27*(n*D) := by
    apply Nat.le_of_mul_le_mul_right _ pd
    rw [Nat.mul_add n _ 1,Nat.mul_one,Nat.mul_left_comm n 2,Nat.mul_left_comm n 3,
      Nat.mul_add n _ 1,Nat.mul_one,← Nat.mul_assoc n D D] at short
    rw [Nat.mul_assoc 27]
    omega
  have cost : m ≤ 34*(n*D) := by omega
  calc
    m^3 ≤ (34*(n*D))^3 := Nat.pow_le_pow_left cost _
    _ = 34^3*(n^3*D^3) := by rw [Nat.mul_pow,Nat.mul_pow n]
    _ ≤ 34^3*(n^3*(8*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)
    _ = 68^3*n^4 := by rw [show (68:Nat)^3 = 34^3*8 by decide,Nat.pow_succ n 3];ac_rfl

theorem build (vertex : Bool) (G : Rel n) (s t : Fin n) :
    ∃ Z : Edges n, Z.length^3 ≤ 68^3*n^4 ∧
      Preserves G (keep G Z) (unit n) (onePair s t) (single true vertex) := by
  classical
  obtain ⟨D,pd,lo,hi⟩ := rounding (show 0 < n by have := s.isLt;omega)
  obtain ⟨p,B,len,start⟩ := initial (positive G) s [t]
  obtain ⟨R,back,cr⟩ := start.2.2 t List.mem_cons_self
  let J := corridor G s t p
  let rel := fun x => Relevant G (tree G p) (unit n) s t (fault p vertex x)
  let X := (List.finRange n).filter fun x => decide (rel x)
  have choose : ∀ x, ∃ r : Request n, r.extra.length ≤ 2 ∧
      (rel x → r.sound J (level G s) x ∧ ∀ U, r.stored J U →
        Supports G (unit n) s t (fault p vertex x) (r.extra ++ U ++ B)) := by
    intro x
    by_cases h : rel x
    · obtain ⟨r,k,a⟩ := reduce start.1 back start.2.1 cr h
      exact ⟨r,k.1,fun _ => ⟨k,a⟩⟩
    exact ⟨⟨s,s,0,[]⟩,Nat.zero_le _,fun j => False.elim (h j)⟩
  let r := fun x => Classical.choose (choose x)
  let Y := X.filter fun x => decide ((r x).len ≤ D*D)
  have nd : Y.Nodup := ((List.nodup_finRange n).sublist
    (show X.Sublist _ from List.filter_sublist)).sublist List.filter_sublist
  have info : ∀ x, x ∈ Y → rel x ∧ (r x).len ≤ D*D := by
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true (List.mem_filter.mp a).2,of_decide_eq_true b⟩
  have below := fun x h => belongs (positive G) start.1 (info x h).1
  obtain ⟨U,long,far⟩ := longPairs J (D*D)
  obtain ⟨V,short,close⟩ := shortPairs (L := D*D) J (level G s) r pd nd
    (fun x a y b => inject (below x a) (below y b))
    (fun i h => ⟨((Classical.choose_spec (choose i)).2 (info i h).1).1,(info i h).2⟩)
  let A := (List.finRange n).flatMap fun i => (r i).extra
  let Z := (A ++ (U ++ V)) ++ B
  have base : B ⊆ Z := fun _ h => List.mem_append_right _ h
  refine ⟨Z,estimate pd lo hi long short ?_,?_⟩
  · have a : A.length ≤ n*2 := by
      unfold A
      rw [List.length_flatMap]
      simpa using sumBound (List.finRange n) (fun i => (r i).extra.length) 2
        (fun i _ => (Classical.choose_spec (choose i)).1)
    unfold Z
    simp only [List.length_append]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at len
    omega
  have eq : onePair s t = rootPairs s [t] := by funext i j; simp [onePair,rootPairs]
  rw [eq]
  apply finish vertex (positive G) start base
  intro x y hy
  have et := List.mem_singleton.mp hy
  subst y
  by_cases hx : rel x
  · obtain ⟨k,ok⟩ := (Classical.choose_spec (choose x)).2 hx
    have route : (r x).stored J (U ++ V) := by
      by_cases small : (r x).len ≤ D*D
      · have mem : x ∈ Y := by simp [Y,X,small,hx]
        exact (close x mem).mono (fun _ _ e => ⟨e.1,List.mem_append_right _ e.2⟩)
      exact (far _ _ _ k.2.1 (Nat.lt_of_not_ge small)).mono
        (fun _ _ e => ⟨e.1,List.mem_append_left _ e.2⟩)
    apply (ok _ route).more
    intro e he
    rcases List.mem_append.mp he with h|h
    · apply List.mem_append_left
      rcases List.mem_append.mp h with i|j
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,i⟩)
      · exact List.mem_append_right _ j
    · exact base h
  rintro b ⟨d,q,k⟩
  have easy : Via G (tree G p) (unit n) s t (fault p vertex x) :=
    Classical.byContradiction (fun bad => hx ⟨⟨_,q⟩,bad⟩)
  obtain ⟨_,w,le⟩ := easy.route q start.1.1 (L := Z) (fun _ _ e => base (start.2.1 _ _ e))
  exact ⟨_,w,Nat.le_trans le k⟩
end SubsetFT.Sharp
