import PartialEFT.Main

namespace PartialEFT.Graph
open Finset
variable {V E : Type} {G : Graph V E} {s t : V} {p : List E}

theorem vertices (w : G.Walk s t p) (simple : G.Simple s t p) :
    ∃ l : List V, l.Nodup ∧ l.length = p.length+1 ∧
      ∀ x ∈ l, ∃ a b, p = a ++ b ∧ G.Walk s x a ∧ G.Walk x t b := by
  induction w with
  | nil s =>
    refine ⟨[s],by simp,rfl,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨[],[],rfl,.nil _,.nil _⟩
  | @cons s u t e p l w ih =>
    obtain ⟨r,nodup,len,h⟩ := ih (by
      rintro a b c x eq i j k
      exact simple (e::a) b c x (by simp [eq]) (.cons l i) j k)
    refine ⟨s::r,List.nodup_cons.mpr ⟨?_,nodup⟩,by simp [len],?_⟩
    · intro m
      obtain ⟨a,b,eq,i,j⟩ := h s m
      have := simple [] (e::a) b s (by simp [eq]) (.nil _) (.cons l i) j
      contradiction
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact ⟨[],_,rfl,.nil _,.cons l w⟩
      obtain ⟨a,b,eq,i,j⟩ := h x m
      exact ⟨e::a,b,by simp [eq],.cons l i,j⟩

variable [LinearOrder E] [LinearOrder V] [Fintype V]

abbrev Row (V E : Type) := V × List E

def choices (G : Graph V E) (D : Finset E) (T : List (Row V E)) (x : V) :=
  T.filter (fun z => decide (z.1 = x)) ++
  T.flatMap fun z => (D.sort (· ≤ ·)).filterMap fun e =>
    if (G.left e = x ∧ G.right e = z.1) ∨ (G.left e = z.1 ∧ G.right e = x)
    then some (x,e::z.2) else none

def table (G : Graph V E) (D : Finset E) (t : V) : ℕ → List (Row V E)
  | 0 => [(t,[])]
  | i+1 =>
    let T := table G D t i
    (univ.sort (· ≤ ·)).filterMap fun x => (G.choices D T x).head?

def search (G : Graph V E) (D : Finset E) (s t : V) (r : ℕ) :=
  ((G.table D t (min r (Fintype.card V))).find? (fun z => decide (z.1 = s))).map Prod.snd

variable {D : Finset E} {i : ℕ} {T : List (Row V E)} {x : V}

omit [Fintype V] in
theorem choices_iff : (s,p) ∈ G.choices D T x ↔ s = x ∧
    ((s,p) ∈ T ∨ ∃ y q e, (y,q) ∈ T ∧ e ∈ D ∧ G.Link e s y ∧ p = e::q) := by
  simp only [choices,List.mem_append,List.mem_filter,decide_eq_true_eq,
    List.mem_flatMap,List.mem_filterMap,mem_sort]
  constructor
  · rintro (⟨a,rfl⟩|⟨⟨y,q⟩,h,e,m,j⟩)
    · exact ⟨rfl,.inl a⟩
    · split at j
      · rename_i z
        cases j
        exact ⟨rfl,.inr ⟨_,_,_,h,m,z,rfl⟩⟩
      · contradiction
  · rintro ⟨rfl,h|⟨y,q,e,m,z,l,rfl⟩⟩
    · exact .inl ⟨h,rfl⟩
    · exact .inr ⟨(y,q),m,e,z,by unfold Link at l; simp [l]⟩

theorem table_sound (h : (s,p) ∈ G.table D t i) : G.InGraph D s t p ∧ p.length ≤ i := by
  induction i generalizing s p with
  | zero =>
    simp [table] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨.nil _, by simp⟩,le_rfl⟩
  | succ i ih =>
    rw [table] at h
    obtain ⟨x,_,l⟩ := List.mem_filterMap.mp h
    obtain ⟨b,eq⟩ := List.head?_eq_some_iff.mp l
    have m : (s,p) ∈ G.choices D (G.table D t i) x := by rw [eq]; simp
    rcases (choices_iff.mp m).2 with a|⟨y,q,e,mem,d,link,rfl⟩
    · exact ⟨(ih a).1,(ih a).2.trans (Nat.le_succ _)⟩
    obtain ⟨⟨w,sub⟩,len⟩ := ih mem
    exact ⟨⟨.cons link w,by simp [d]; exact sub⟩,Nat.succ_le_succ len⟩

theorem table_complete (w : G.InGraph D s t p) (len : p.length ≤ i) :
    ∃ q, (s,q) ∈ G.table D t i := by
  induction i generalizing s p with
  | zero =>
    have eq : p = [] := by simpa using len
    subst p
    cases w.1
    exact ⟨[],by simp [table]⟩
  | succ i ih =>
    let T := G.table D t i
    have ne : ∃ q, (s,q) ∈ G.choices D T s := by
      obtain ⟨walk,sub⟩ := w
      cases walk with
      | nil =>
        obtain ⟨q,m⟩ := ih ⟨.nil t,by simp⟩ (by simp)
        exact ⟨q,choices_iff.mpr ⟨rfl,.inl m⟩⟩
      | @cons s y t e p l j =>
        obtain ⟨q,m⟩ := ih ⟨j,fun d hd => sub d (by simp [hd])⟩ (Nat.le_of_succ_le_succ len)
        exact ⟨_,choices_iff.mpr ⟨rfl,.inr ⟨y,q,e,m,sub _ (by simp),l,rfl⟩⟩⟩
    cases eq : G.choices D T s with
    | nil => simp [eq] at ne
    | cons z r =>
      obtain ⟨x,q⟩ := z
      have a : (x,q) ∈ G.choices D T s := by rw [eq]; simp
      obtain rfl := (choices_iff.mp a).1
      exact ⟨q,List.mem_filterMap.mpr ⟨_,by simp, List.head?_eq_some_iff.mpr ⟨r,eq⟩⟩⟩

theorem search_yes (h : G.search D s t i = some p) : G.InGraph D s t p ∧ p.length ≤ i := by
  unfold search at h
  generalize eq : List.find? _ _ = a at h
  cases a with
  | none => contradiction
  | some z =>
    obtain ⟨x,q⟩ := z
    have xs : x = s := by simpa using List.find?_some eq
    subst x
    cases h
    obtain ⟨w,l⟩ := table_sound (List.mem_of_find?_eq_some eq)
    exact ⟨w,l.trans (min_le_left _ _)⟩

theorem search_no (h : G.search D s t i = none) (w : G.InGraph D s t p) : i < p.length := by
  by_contra! len
  obtain ⟨q,j,z,sub⟩ := w.1.reduce
  obtain ⟨l,n,k,_⟩ := vertices j z
  have lt := n.length_le_card
  obtain ⟨r,m⟩ := table_complete (D := D) ⟨j,fun e he => w.2 _ (sub.subset he)⟩
    (le_min (sub.length_le.trans len) (by omega : q.length ≤ Fintype.card V))
  unfold search at h
  rw [Option.map_eq_none_iff,List.find?_eq_none] at h
  exact h _ m (by simp)

end PartialEFT.Graph
