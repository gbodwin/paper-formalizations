import DynamicSpanners.Edits.Output

namespace DynamicSpanners
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Count data mutations to the current input arcs, incoming table records, star witnesses,
partial 3-spanner witnesses, and ordered residual, all as finite-set edits. -/
def mutations (d : ℕ) (S : Finset V) (g h : Graph V) :=
  edits g h + delta (records g S g) (records h S h) + delta (stars g S) (stars h S) +
    edits (A3 g S) (A3 h S) + edits (B d g) (B d h)

theorem mutations_refl (d : ℕ) (S : Finset V) (g : Graph V) : mutations d S g g = 0 := by
  simp [mutations,no_edits,delta]

theorem flip_delta {I : Type*} [DecidableEq I] (x y : Finset I) : delta x y = delta y x := Nat.add_comm ..

theorem mutations_rev (d : ℕ) (S : Finset V) (g h : Graph V) :
    mutations d S g h = mutations d S h g := by
  unfold mutations
  rw [edits_comm g h, flip_delta (records g S g), flip_delta (stars g S), edits_comm (A3 g S),edits_comm (B d g)]

theorem local_mutations (d : ℕ) (S : Finset V) (g : Graph V) {u v : V} {W : ℕ}
    (deg : Degree (insert (u,v) g) W) : mutations d S g (insert (u,v) g) ≤ 13 + 12*W := by
  have a : edits g (insert (u,v) g) ≤ 1 := by
    have sub : insert (u,v) g \ g ⊆ {(u,v)} := by
      intro x
      simp
      grind
    have empty := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert (u,v) g)
    rw [edits,empty,Finset.card_empty,Nat.zero_add]
    exact (Finset.card_le_card sub).trans (Finset.card_singleton _).le
  have b := records_delta g S deg
  have c := star_delta g S u v
  have e := three_delta g S deg
  have z : edits (B d g) (B d (insert (u,v) g)) ≤ 4 :=
    Nat.add_le_add (B_insert g d u v).2 (B_insert g d u v).1
  unfold mutations
  omega

def tableMutations (d : ℕ) (S : Finset V) : List (Graph V) → List (Graph V) → ℕ
  | g::gs,h::hs => mutations d S g h + tableMutations d S gs hs
  | _,_ => 0

theorem table_refl (d : ℕ) (S : Finset V) (gs : List (Graph V)) :
    tableMutations d S gs gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [tableMutations,mutations_refl,ih,Nat.add_zero]

theorem table_rev (d : ℕ) (S : Finset V) (gs hs : List (Graph V)) :
    tableMutations d S gs hs = tableMutations d S hs gs := by
  induction gs generalizing hs with
  | nil => cases hs <;> rfl
  | cons g gs ih =>
    cases hs with
    | nil => rfl
    | cons h hs => rw [tableMutations,tableMutations,mutations_rev,ih]

theorem table_one (d : ℕ) (S : Finset V) {gs hs : List (Graph V)} (c : Change gs hs)
    {W : ℕ} (b : Slots W hs) : tableMutations d S gs hs ≤ 13 + 12*W := by
  induction c with
  | head g gs e =>
    rw [tableMutations,table_refl,Nat.add_zero]
    exact local_mutations d S g (u := e.1) (v := e.2) (b _ (List.mem_cons_self ..))
  | tail g _ ih =>
    rw [tableMutations,mutations_refl,Nat.zero_add]
    exact ih fun x k => b x (List.mem_cons_of_mem g k)

/-- Accumulate per-operation changes, so removing and restoring a record in a
single batch counts both edits. The next state uses exactly the original fold. -/
def trace (d : ℕ) (S : Finset V) (op : List (Graph V) → V × V → List (Graph V)) :
    List (Graph V) → List (V × V) → ℕ
  | _, [] => 0
  | gs, e::es => tableMutations d S gs (op gs e) + trace d S op (op gs e) es

theorem trace_bound (d : ℕ) (S : Finset V) {W : ℕ} (op : List (Graph V) → V × V → List (Graph V))
    (locality : ∀ gs e, Slots W gs → Slots W (op gs e) ∧
      (op gs e = gs ∨ Change gs (op gs e) ∨ Change (op gs e) gs))
    (es : List (V × V)) {gs : List (Graph V)} (a : Slots W gs) :
    Slots W (es.foldl op gs) ∧ (es.foldl op gs).length = gs.length ∧
    trace d S op gs es ≤ (13+12*W) * es.length := by
  induction es generalizing gs with
  | nil => exact ⟨a,rfl,Nat.zero_le _⟩
  | cons e es ih =>
    obtain ⟨q,c⟩ := locality gs e a
    obtain ⟨r,l,b⟩ := ih q
    have same : (op gs e).length = gs.length := by
      rcases c with eq | h | h
      · rw [eq]
      · exact h.length.symm
      · exact h.length
    refine ⟨r,l.trans same,?_⟩
    rw [trace,List.length_cons,Nat.mul_succ,Nat.add_comm ((13+12*W)*es.length)]
    apply Nat.add_le_add _ b
    rcases c with eq | h | h
    · rw [eq,table_refl]; exact Nat.zero_le _
    · exact table_one d S h q
    · rw [table_rev]; exact table_one d S h a

noncomputable def charge (d : ℕ) (S : Finset V) (s : ℕ) (gs : List (Graph V)) (g : Graph V) :=
  let removed := (combine gs \ g).toList
  let inserted := (g \ combine gs).toList
  trace d S (fun a e => dropArc e a) gs removed +
    trace d S (fun a e => put s e a) (drops gs removed) inserted

theorem charge_bound (d : ℕ) (S : Finset V) {s W : ℕ} (le : s ≤ W)
    {gs : List (Graph V)} (a : Slots W gs) (g : Graph V) :
    charge d S s gs g ≤ (13+12*W)*edits (combine gs) g := by
  have rem (gs : List (Graph V)) (e : V × V) (h : Slots W gs) :
      Slots W (dropArc e gs) ∧ (dropArc e gs = gs ∨ Change gs (dropArc e gs) ∨ Change (dropArc e gs) gs) :=
    (drop_local e h).imp id (Or.imp id Or.inr)
  have add (gs : List (Graph V)) (e : V × V) (h : Slots W gs) :
      Slots W (put s e gs) ∧ (put s e gs = gs ∨ Change gs (put s e gs) ∨ Change (put s e gs) gs) :=
    (put_local e le h).imp id (Or.imp id Or.inl)
  obtain ⟨q,_,l⟩ := trace_bound d S (fun b x => dropArc x b) rem (combine gs \ g).toList a
  have r := (trace_bound d S (fun b x => put s x b) add (g \ combine gs).toList q).2.2
  rw [Finset.length_toList] at l r
  conv => rhs; unfold edits; rw [Nat.mul_add]
  exact Nat.add_le_add l r
end DynamicSpanners
