import LocalError.PlusTwo
import LocalError.Coordinates
namespace LocalError.Ordered
open SimpleGraph Finset

variable {A B : Type} [LinearOrder B]

def chooseMin (key : A → B) : List A → Option A
  | [] => none
  | x :: xs =>
    match chooseMin key xs with
    | none => some x
    | some y => if key x ≤ key y then some x else some y

theorem empty_iff (key : A → B) (xs : List A) : chooseMin key xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [chooseMin]
  | cons x xs =>
    rw [chooseMin]
    split
    · simp
    · split <;> simp

/-- A strictly worse prefix rules out skipping an earlier tied minimum. -/
theorem first_min (key : A → B) (xs : List A) {x : A} (h : chooseMin key xs = some x) :
    (∀ y ∈ xs, key x ≤ key y) ∧
    ∃ l r, xs = l ++ x :: r ∧ ∀ y ∈ l, key x < key y := by
  induction xs generalizing x with
  | nil => simp [chooseMin] at h
  | cons a xs ih =>
    rw [chooseMin] at h
    cases he : chooseMin key xs with
    | none =>
      rw [he] at h
      obtain rfl := Option.some.inj h
      rw [(empty_iff ..).mp he]
      exact ⟨by simp,[],[],rfl,by simp⟩
    | some b =>
      rw [he] at h
      have hb := ih he
      by_cases ha : key a ≤ key b
      · simp only [ha,↓reduceIte,Option.some.injEq] at h
        subst x
        refine ⟨?_,[],xs,rfl,by simp⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        exact ha.trans (hb.1 y hy)
      · simp only [ha,↓reduceIte,Option.some.injEq] at h
        subst x
        obtain ⟨hm,l,r,he',hl⟩ := hb
        refine ⟨?_,a::l,r,by rw [he'];rfl,?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact le_of_not_ge ha
          exact hm _ hy
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact lt_of_not_ge ha
        exact hl _ hy

variable {V : Type} [DecidableEq V]

def stop (G : SimpleGraph V) (s t : V) : List (G.Walk s t) :=
  if h : s = t then [h ▸ (Walk.nil : G.Walk s s)] else []

def walks (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    ℕ → (s t : V) → List (G.Walk s t)
  | 0,s,t => stop G s t
  | k+1,s,t => stop G s t ++ vs.flatMap fun v =>
      if h : G.Adj s v then (walks G vs k v t).map (Walk.cons h) else []

theorem walks_complete (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (hv : ∀ v, v ∈ vs) (k : ℕ) {s t : V} (p : G.Walk s t) (h : p.length ≤ k) :
    p ∈ walks G vs k s t := by
  induction k generalizing s with
  | zero =>
    cases p with
    | nil => simp [walks,stop]
    | cons => simp at h
  | succ k ih =>
    rw [walks]
    cases p with
    | nil => simp [stop]
    | @cons s v t a q =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨v,hv v,?_⟩
      rw [dite_eq_left a]
      exact List.mem_map.mpr ⟨q,ih q (by simpa using h),rfl⟩
end LocalError.Ordered
