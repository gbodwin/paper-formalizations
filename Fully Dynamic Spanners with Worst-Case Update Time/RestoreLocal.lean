import RestoreColors
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V]

def tags : Op V → Finset (V × ℕ)
  | .cell u (j,_) => {(u,j),(u,j-1)}
  | _ => ∅

def focus : List (Op V) → Finset (V × ℕ)
  | [] => ∅
  | z::zs => tags z ∪ focus zs

theorem focus_size (l : List (Op V)) : (focus l).card ≤ 2*l.length := by
  induction l with
  | nil => simp [focus]
  | cons z zs ih =>
    rw [focus,List.length_cons,Nat.mul_succ,Nat.add_comm (2*zs.length)]
    apply (card_union_le ..).trans
    apply Nat.add_le_add _ ih
    cases z with
    | arc | idle => simp [tags]
    | cell u a =>
      obtain ⟨j,x⟩ := a
      exact (card_insert_le ..).trans (by rw [card_singleton])

theorem far (l : List (Op V)) (g : Scene V) (u : V) (j : ℕ) (no : (u,j) ∉ focus l) :
    win (g.cells u) j = win ((l.foldl act g).cells u) j := by
  induction l generalizing g with
  | nil => rfl
  | cons z zs ih =>
    rw [focus,mem_union,not_or] at no
    rw [List.foldl_cons,← ih _ no.2]
    cases z with
    | arc | idle => rfl
    | cell v a =>
      obtain ⟨i,x⟩ := a
      by_cases h : u=v
      · subst v
        have q := no.1
        simp [tags] at q
        have b : j+1≠i := by omega
        simp [win,act,run,q.1,b]
      · simp [act,h]

variable [Fintype V]
def around (K : ℕ) (w : Bank V) (J : Finset (V × ℕ)) :=
  J.biUnion (fun p => addr p.1 (pane K w p.1 p.2))

theorem around_le {K : ℕ} (kp : 0<K) (w : Bank V) (J : Finset (V × ℕ)) :
    (around K w J).card ≤ J.card*(2*K) := by
  apply unionBound
  intro p _
  apply card_image_le.trans
  rw [Nat.two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (bounded kp ..) (bounded kp ..))

def scanBoth (K : ℕ) (w : Bank V) (e : V × V) :=
  let z := edit K w e
  around K w (focus z.2) ∪ around K z.1 (focus z.2)

def dirty (K : ℕ) (w : Bank V) (e : V × V) :=
  let X := scanBoth K w e
  insert e (X ∪ X.image Prod.swap)

theorem dirty_le {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (e : V × V) :
    (dirty K w e).card ≤ 112*K+1 := by
  have h := (edit_ok kp ok e).2.2.1
  have p := (focus_size (edit K w e).2).trans (Nat.mul_le_mul_left _ h)
  have q (v : Bank V) := (around_le kp v _).trans (Nat.mul_le_mul_right _ p)
  have a : (scanBoth K w e).card ≤ 56*K :=
    (card_union_le ..).trans ((Nat.add_le_add (q w) (q (edit K w e).1)).trans (le_of_eq (by ring)))
  apply (card_insert_le ..).trans
  exact Nat.succ_le_succ ((card_union_le ..).trans
    ((Nat.add_le_add a (card_image_le.trans a)).trans (le_of_eq (by ring))))

theorem quiet {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V)
    (u v c : V) (no : (u,v) ∉ scanBoth K w e) :
    label (panels K w) S u v c ↔ label (panels K (edit K w e).1) S u v c := by
  rw [named,named]
  have eq := (edit_ok kp ok e).2.2.2.2
  apply exists_congr
  intro j
  by_cases m : (u,j) ∈ focus (edit K w e).2
  · have n (a : v ∈ pane K w u j) : False := no (mem_union_left _ (mem_biUnion.mpr
      ⟨(u,j),m,mem_image.mpr ⟨v,a,rfl⟩⟩))
    have b (a : v ∈ pane K (edit K w e).1 u j) : False := no (mem_union_right _ (mem_biUnion.mpr
      ⟨(u,j),m,mem_image.mpr ⟨v,a,rfl⟩⟩))
    exact ⟨fun a => (n a.1).elim,fun a => (b a.1).elim⟩
  · have a := far _ (w.view K) u j m
    rw [eq] at a
    rw [pane,pane,a]

theorem unchanged {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e f : V × V)
    (no : f ∉ dirty K w e) (p : V × V) :
    f ∈ bucket w.graph (panels K w) S p ↔
    f ∈ bucket (edit K w e).1.graph (panels K (edit K w e).1) S p := by
  simp only [dirty,mem_insert,mem_union,not_or] at no
  have r : f.swap ∉ scanBoth K w e := fun m => no.2.2 (mem_image.mpr ⟨_,m,Prod.swap_swap f⟩)
  rw [bucket,bucket,mem_filter,mem_filter,(edit_ok kp ok e).1,flip_mem,
    quiet kp ok S e f.1 f.2 p.1 no.2.1,quiet kp ok S e f.2 f.1 p.2 r]
  simp [no.1]

end DynamicSpanners.Restore
