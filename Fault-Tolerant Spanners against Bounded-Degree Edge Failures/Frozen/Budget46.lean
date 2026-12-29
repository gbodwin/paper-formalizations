prelude
import Stages46
namespace Bits46
open JointCover Host Fabric Flow36 LocalGraph Event38
variable {U F : Type}

theorem zip_entry {a b : Table U F} {r : Flow36.Row U F}
    (h : r ∈ List.zipWith (· ++ ·) a b) : ∃ x ∈ a, ∃ y ∈ b, x++y = r := by
  induction a generalizing b with
  | nil => contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      rw [List.zipWith_cons_cons] at h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨x,.head _,y,.head _,rfl⟩
      · obtain ⟨u,hu,v,hv,rfl⟩ := ih h
        exact ⟨u,.tail _ hu,v,.tail _ hv,rfl⟩

theorem depth (y : U) (L : Nat) (P : Pack U F) :
    (stack y L P).length ≤ L ∧ ∀ r ∈ stack y L P, r.length ≤ P.length := by
  induction P with
  | nil =>
    refine ⟨by simp [stack],?_⟩
    intro r hr
    rw [(List.mem_replicate.mp hr).2]
    exact Nat.zero_le _
  | cons z P ih =>
    obtain ⟨n,p⟩ := z
    rw [stack]
    refine ⟨by rw [List.length_zipWith];exact Nat.le_trans (Nat.min_le_right ..) ih.1,?_⟩
    intro r hr
    obtain ⟨a,ha,b,hb,rfl⟩ := zip_entry hr
    have h1 : a.length = 1 := by
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        rfl
      · rw [(List.mem_replicate.mp h).2]
        rfl
    rw [List.length_append,h1,List.length_cons]
    have := ih.2 b hb
    omega

theorem table (y : U) (L : Nat) (P : Pack U F) : cells (stack y L P) ≤ L*P.length := by
  have h := depth y L P
  exact Nat.le_trans (mono (z := fun _ => P.length) h.2)
    (by rw [mconst];exact Nat.mul_le_mul_right _ h.1)

variable [DecidableEq U]
theorem aligned (x : U) (T : Table U F) (f : U → Nat) (k : Nat) :
    cells (align x T f k) ≤ cells T + T.length := by
  induction T generalizing f k with
  | nil => exact Nat.le_refl _
  | cons r T ih =>
    unfold cells at *
    rw [align,mcons,mcons,List.length_cons]
    have hi := ih (side Arc.dst r) (k-launch x f r)
    unfold hold
    split
    · omega
    · rw [List.length_cons];omega

theorem cap (x : U) (n : Nat) (T : Table U F) : (takePath x n T).amt ≤ n := by
  induction T generalizing x n with
  | nil => exact Nat.le_refl _
  | cons r T ih =>
    rw [takePath]
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (ih _ _) (Nat.min_le_left ..)

theorem peel_size (x : U) (n k : Nat) (T : Table U F) :
    (peel x k n T).length ≤ k ∧ mass (peel x k n T) Prod.fst ≤ n := by
  induction k generalizing n T with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    rw [peel]
    split
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · obtain ⟨a,b⟩ := ih (n-(takePath x n T).amt) (takePath x n T).rest
      refine ⟨Nat.succ_le_succ a,?_⟩
      rw [mcons]
      exact Nat.le_trans (Nat.add_le_add_left b _) (Nat.le_of_eq (Nat.add_sub_of_le (cap x n T)))

theorem decoded (x : U) (n : Nat) (T : Table U (Twin.Edge F)) :
    (Twin.decode x n T).length ≤ cells T + T.length + 1 ∧
    mass (Twin.decode x n T) Prod.fst ≤ n := by
  let A := align x T (fun _ => 0) n
  have h := peel_size x n (max (cells A) 1) A
  rw [Twin.decode,List.length_map,mapMass]
  refine ⟨Nat.le_trans h.1 ?_,h.2⟩
  have ha : cells A ≤ cells T + T.length := aligned .. 
  omega

theorem record_cap (x y : U) (n : Nat) (T : Table U F) :
    (pack x y n T).length ≤ cells T+1 ∧ base (pack x y n T) ≤ n := by
  rw [pack,List.length_map,base,mapMass]
  have h := peel_size x n (max (cells T) 1) T
  exact ⟨Nat.le_trans h.1 (by omega),h.2⟩

omit [DecidableEq U] in
theorem best_cap {A : Type} {c : Nat} (hc : 0 < c)
    (u : Twin.Label A F → Nat) (l : List (Twin.Label A F)) :
    (Twin.best (Twin.cap (fun _ => 1) c) u l).num ≤ c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [Twin.best]
    split
    · exact ih
    · split
      · exact ih
      · cases i
        · exact hc
        · exact Nat.le_refl _
end Bits46
