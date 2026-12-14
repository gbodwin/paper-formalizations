import OnlineReachabilityPreservers.ShoreSelection

/-! Compute both scale indices on the chosen source before sampling.
Index zero on the incoming side includes the case of no return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src : Family n p} {i : Fin p} {x y : Fin n}

def Moves (src : Family n p) (W : ℕ) (i : Fin p) (x : Fin n) :=
  ∃ w, Reach src W i x w 1

theorem moves_of_cross (one : Unique src) (on : x ∈ src i)
    (e : Cross src W i x 2) : Moves src W i x := by
  obtain ⟨y,l,path,nd,off,len,mem,lt⟩ := e
  cases path with
  | nil => exact (lt_irrefl _ lt).elim
  | @cons j _ u _ a xu rest =>
    simp only [List.mem_cons,not_or] at off
    cases rest with
    | nil => exact (listBefore_ne xu (one off.1 on xu.1 mem xu.2.1)).elim
    | @cons k _ z _ b uz rem =>
      have nil : b = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst b
      cases rem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at off
      exact ⟨y,on,mem,lt,j,k,u,by simpa using (List.nodup_cons.mp nd).1,
        Ne.symm off.1,Ne.symm off.2,xu,uz⟩

theorem Reach.bound (ss : ∀ i, (src i).Nodup) {d : ℕ} (h : Reach src W i x y d) : d ≤ n := by
  have high : (src i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (ss i)]
    simpa using card_le_univ (src i).toFinset
  exact (Nat.le_add_left _ _).trans (h.2.2.1.trans
    ((Nat.div_le_self _ W).trans ((List.idxOf_le_length ..).trans high)))

open scoped Classical in
noncomputable def index (n : ℕ) (P : ℕ → Prop) : Fin (n+1) :=
  let U := insert 0 (univ.filter fun k : Fin (n+1) => P (2^k.val))
  U.max' ⟨0,mem_insert_self ..⟩

theorem index_bounds (P : ℕ → Prop) (bound : ∀ d, P d → d ≤ n) :
    (index n P = 0 ∨ P (2^(index n P).val)) ∧ ¬ P (2^((index n P).val+1)) := by
  classical
  let U := insert 0 (univ.filter fun k : Fin (n+1) => P (2^k.val))
  constructor
  · have m : index n P ∈ U := max'_mem _ _
    simpa [U] using m
  intro h
  have le := bound _ h
  have small := Nat.lt_two_pow_self (n := (index n P).val + 1)
  let z : Fin (n+1) := ⟨(index n P).val+1,by omega⟩
  have mem : z ∈ U := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
  have top : z ≤ index n P := le_max' _ _ mem
  exact (Nat.lt_irrefl _ (show (index n P).val < (index n P).val from top))

noncomputable def left (src : Family n p) (W : ℕ) : Plan n p :=
  fun i x => index n fun d => ∃ w, Reach src W i x w d

noncomputable def right (src : Family n p) (W : ℕ) : Plan n p :=
  fun i x => index n fun d => ∃ v, Reach src W i v x d

theorem fits (ss : ∀ i, (src i).Nodup) (go : Moves src W i x) :
    Fits src W i x (left src W i x) (right src W i x) := by
  obtain ⟨a,b⟩ := index_bounds (n:=n) (fun d => ∃ w, Reach src W i x w d)
    (fun _ h => h.elim fun _ e => e.bound ss)
  obtain ⟨c,d⟩ := index_bounds (n:=n) (fun k => ∃ v, Reach src W i v x k)
    (fun _ h => h.elim fun _ e => e.bound ss)
  refine ⟨?_,c.imp_left (fun h => congrArg Fin.val h),fun w e => b ⟨w,e⟩,fun v e => d ⟨v,e⟩⟩
  rcases a with zero | ok
  · unfold left
    rw [zero,Fin.val_zero,pow_zero]
    exact go
  exact ok

end OnlineReachabilityPreservers.Shore
