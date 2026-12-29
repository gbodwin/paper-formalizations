import Directed.Exact
namespace Directed.Program
open Finset Witness
variable {V K : Type} [LinearOrder V] [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Cache (X Y : Type) where
  entries : List (X × Y)
  fallback : X → Y

def Cache.read {X Y : Type} [DecidableEq X] (t : Cache X Y) (x : X) : Y :=
  match t.entries.lookup x with
  | some v => v
  | none => t.fallback x

def cache {X Y : Type} (l : List X) (f : X → Y) : Cache X Y :=
  ⟨l.map (fun x => (x,f x)), f⟩

theorem cache_eq {X Y : Type} [DecidableEq X] (l : List X) (f : X → Y) :
    (cache l f).read = f := by
  ext x
  induction l with
  | nil => simp [Cache.read,cache]
  | cons y l ih =>
    by_cases h : x = y
    · simp [Cache.read,cache,h]
    · have e : (x == y) = false := by simpa using h
      simpa [Cache.read,cache,List.lookup,e] using ih

def len (u : V → K) (t : List V) := (t.map u).sum
def least (u : V → K) : List (List V) → Option (List V)
  | [] => none
  | t::q => match least u q with
    | none => some t
    | some z => if len u z ≤ len u t then some z else some t

omit [LinearOrder V] [Fintype V] [IsStrictOrderedRing K] in
theorem least_spec (u : V → K) (l : List (List V)) :
    (∀ t, least u l = some t → t ∈ l) ∧
    (∀ t ∈ l, ∃ z, least u l = some z ∧ len u z ≤ len u t) := by
  induction l with
  | nil => simp [least]
  | cons t l ih =>
    rw [least]
    cases e : least u l with
    | none =>
      have he (x) : x ∉ l := by
        intro hx
        obtain ⟨z,hz,_⟩ := ih.2 _ hx
        simp [e] at hz
      simp [he]
    | some z =>
      have hz := ih.1 z e
      have hh : ∀ x ∈ l, len u z ≤ len u x := by
        intro x hx
        obtain ⟨y,hy,h⟩ := ih.2 _ hx
        simpa [show y = z by simp [e] at hy; exact hy.symm] using h
      by_cases h : len u z ≤ len u t
      · simp [h,hz]; exact hh
      · have hl := le_of_not_ge h
        have hm := fun x hx => hl.trans (hh x hx)
        simp [h]; exact hm

variable (G : V → V → Prop) [DecidableRel G] (S : Finset V) (u : V → K) (b : V)
def direct (a : V) : Option (List V) := if a = b ∨ G a b then some [] else none

def choices (prev : V → Option (List V)) (a : V) :=
  (direct G b a).toList ++ (S.sort (· ≤ ·)).filterMap fun x =>
    if G a x then (prev x).map (x :: ·) else none

def dpt : ℕ → Cache V (Option (List V))
  | 0 => cache (univ.sort (· ≤ ·)) (direct G b)
  | k+1 =>
    let prev := dpt k
    cache (univ.sort (· ≤ ·)) (fun a => least u (choices G S b prev.read a))

def dp (k : ℕ) := (dpt G S u b k).read

omit [IsStrictOrderedRing K] in
theorem dp_step (k : ℕ) (a : V) :
    dp G S u b (k+1) a = least u (choices G S b (dp G S u b k) a) := by
  rw [dp,dpt,cache_eq]
  rfl

variable {G S u b}
omit [Fintype V] in
theorem mem_choices {prev : V → Option (List V)} {a : V} {l : List V} :
    l ∈ choices G S b prev a ↔
      ((a=b ∨ G a b) ∧ l = []) ∨
      ∃ x ∈ S, G a x ∧ ∃ t, prev x = some t ∧ x::t = l := by
  rw [choices,List.mem_append,Option.mem_toList,List.mem_filterMap]
  simp [direct,ite_eq_iff,Option.map_eq_some_iff]
variable {a : V} {l : List V} {k : ℕ}
omit [IsStrictOrderedRing K] in
theorem dp_path (e : dp G S u b k a = some l) :
    Trace G a b l ∧ ∀ x ∈ l, x ∈ S := by
  induction k generalizing a l with
  | zero =>
    simp [dp,dpt,cache_eq,direct,ite_eq_iff] at e
    rcases e with ⟨rfl|h,rfl⟩
    · exact ⟨.stay _,by simp⟩
    · exact ⟨.edge h,by simp⟩
  | succ k ih =>
    rw [dp_step] at e
    rcases mem_choices.mp ((least_spec _ _).1 _ e) with ⟨rfl|h,rfl⟩ | ⟨x,hx,h,t,ht,rfl⟩
    · exact ⟨.stay _,by simp⟩
    · exact ⟨.edge h,by simp⟩
    · exact ⟨.step h (ih ht).1,List.forall_mem_cons.mpr ⟨hx,(ih ht).2⟩⟩

theorem dp_min (u : V → K) (p : Trace G a b l) (hs : ∀ x ∈ l, x ∈ S) (hn : l.length ≤ k) :
    ∃ t, dp G S u b k a = some t ∧ len u t ≤ len u l := by
  induction k generalizing a l with
  | zero =>
    have e : l = [] := by simpa using hn
    subst l
    cases p with
    | stay => exact ⟨[],by simp [dp,dpt,cache_eq,direct]⟩
    | edge h => exact ⟨[],by simp [dp,dpt,cache_eq,direct,h]⟩
  | succ k ih =>
    rw [dp_step]
    cases p with
    | stay => exact (least_spec _ _).2 _ (mem_choices.mpr (.inl ⟨.inl rfl,rfl⟩))
    | edge h => exact (least_spec _ _).2 _ (mem_choices.mpr (.inl ⟨.inr h,rfl⟩))
    | @step _ _ x l h ht =>
      obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hs
      obtain ⟨t,he,hc⟩ := ih ht hl (by simpa using hn)
      obtain ⟨y,hy,hb⟩ := (least_spec u (choices G S b (dp G S u b k) _)).2 _ (mem_choices.mpr
        (.inr ⟨x,hx,h,t,he,rfl⟩))
      exact ⟨y,hy,hb.trans (by simpa [len] using hc)⟩

def best (G : V → V → Prop) [DecidableRel G] (S : Finset V) (u : V → K) (a b : V) :=
  dp G S u b (Fintype.card V) a

theorem best_min (hu : ∀ x, 0 ≤ u x) {A : Finset V} (ha : A ⊆ S) (h : Can G A a b) :
    ∃ t, best G S u a b = some t ∧ len u t ≤ ∑ x ∈ A, u x := by
  obtain ⟨l,hl,hs⟩ := h.simple
  have hn : l.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl.2.1]
    exact card_le_univ _
  obtain ⟨t,he,hc⟩ := dp_min u hl.1 (fun x hx => ha (hs x hx)) hn
  refine ⟨t,he,hc.trans ?_⟩
  rw [len,← List.sum_toFinset _ hl.2.1]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => hs x (List.mem_toFinset.mp hx)) (fun x _ _ => hu x)
end Directed.Program
