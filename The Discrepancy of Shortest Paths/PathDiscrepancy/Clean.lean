import PathDiscrepancy.Relax
import PathDiscrepancy.TiedPaths

/-! Remove zero-cost detours when uniqueness is assumed only on simple
paths. Use a direct list scan to find the first repeated vertex. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {s t : V} {p : List V}

def cut (x : V) : List V → List V
  | [] => []
  | y::ys => if x = y then y::ys else cut x ys

def clean : List V → List V
  | [] => []
  | x::xs =>
    let q := clean xs
    if x ∈ q then cut x q else x::q

theorem cut_eq (x : V) (l r : List V) (h : x ∉ l) : cut x (l ++ x::r) = x::r := by
  induction l with
  | nil => simp [cut]
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at h
    simp [cut,h.1,ih h.2]

theorem clean_spec (nn : NoNegative a w) (hp : route a s t p) :
    route a s t (clean p) ∧ (clean p).Nodup ∧ cost w (clean p) ≤ cost w p := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at hp
  | singleton x => exact ⟨hp,by simp [clean],le_rfl⟩
  | cons_cons x y b _ ih =>
    have e : x = s := Option.some.inj hp.1
    subst s
    obtain ⟨edge,chain⟩ := List.isChain_cons_cons.mp hp.2.2
    have tail : route a y t (y::b) := ⟨rfl,by simpa using hp.2.1,chain⟩
    obtain ⟨hq,nq,le⟩ := ih y tail
    rw [clean]
    generalize clean (y::b) = q at hq nq le ⊢
    obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp hq.1
    have walk := List.isChain_cons_cons.mpr (show a x y ∧ (y::ys).IsChain a from ⟨edge,hq.2.2⟩)
    have le' : cost w (x::y::ys) ≤ cost w (x::y::b) := add_le_add_right le _
    by_cases seen : x ∈ y::ys
    · rw [ite_eq_left seen]
      obtain ⟨l,r,eq⟩ := List.append_of_mem seen
      rw [eq]
      have miss : x ∉ l := by
        have z := nq
        rw [eq] at z
        exact fun u => (List.nodup_append.mp z).2.2 _ u _ (by simp) rfl
      rw [cut_eq _ _ _ miss]
      have path : ((x::l) ++ x::r).IsChain a := by rw [List.cons_append,← eq]; exact walk
      have cycle : route a x x ((x::l) ++ [x]) :=
        ⟨rfl,List.getLast?_eq_some_iff.mpr ⟨x::l,rfl⟩,(List.isChain_split.mp path).1⟩
      have fin := hq.2.1
      rw [eq,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at fin
      rw [eq] at nq le'
      rw [← List.cons_append,cost_join] at le'
      exact ⟨⟨rfl,fin,(List.isChain_split.mp path).2⟩,(List.nodup_append.mp nq).2.1,
        (le_add_of_nonneg_left (nn _ _ cycle)).trans le'⟩
    rw [ite_eq_right seen]
    exact ⟨⟨rfl,by simpa using hq.2.1,walk⟩,List.nodup_cons.mpr ⟨seen,nq⟩,le'⟩

end PathDiscrepancy.Search
