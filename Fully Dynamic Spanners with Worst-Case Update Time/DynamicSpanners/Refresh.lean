import DynamicSpanners.Groups

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def edits (g h : Graph V) := (g \ h).card + (h \ g).card

omit [Fintype V] in
theorem edits_comm (g h : Graph V) : edits g h = edits h g := Nat.add_comm ..

omit [Fintype V] in
theorem edits_tri (g h j : Graph V) : edits g j ≤ edits g h + edits h j := by
  have one (a b c : Graph V) : (a \ c).card ≤ (a \ b).card + (b \ c).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x
    simp only [mem_union,mem_sdiff]
    grind
  unfold edits
  have := one g h j
  have := one j h g
  omega

variable {gs hs : List (Graph V)} {s : ℕ}

theorem Change.bound (c : Change gs hs) (d : ℕ) :
    edits (remnant d gs) (remnant d hs) ≤ 4 :=
  Nat.add_le_add (c.recourse d).2 (c.recourse d).1

def adds (s : ℕ) (gs : List (Graph V)) (es : List (V × V)) :=
  es.foldl (fun a e => put s e a) gs

def drops (gs : List (Graph V)) (es : List (V × V)) :=
  es.foldl (fun a e => dropArc e a) gs

theorem adds_spec (es : List (V × V)) (p : Packed s gs)
    (nodup : es.Nodup) (freshAll : Disjoint es.toFinset (combine gs)) (room : Degree (combine gs ∪ es.toFinset) (gs.length * s)) (d : ℕ) :
    Packed s (adds s gs es) ∧ (adds s gs es).length = gs.length ∧
    combine (adds s gs es) = combine gs ∪ es.toFinset ∧
    edits (remnant d gs) (remnant d (adds s gs es)) ≤ 4 * es.length := by
  induction es generalizing gs with
  | nil => simp [adds, p, edits]
  | cons e es ih =>
    have freshOrSkip : ∀ a : List (Graph V), Packed s a → a.length = gs.length →
        combine a = insert e (combine gs) → edits (remnant d gs) (remnant d a) ≤ 4 →
        Packed s (adds s a es) ∧ (adds s a es).length = gs.length ∧
        combine (adds s a es) = combine gs ∪ (e::es).toFinset ∧
        edits (remnant d gs) (remnant d (adds s a es)) ≤ 4 * (e::es).length := by
      intro a pa len eq b
      have eq' : combine a ∪ es.toFinset = combine gs ∪ (e::es).toFinset := by
        rw [eq, List.toFinset_cons, insert_union, union_insert]
      obtain ⟨q,l,r,t⟩ := ih pa (List.nodup_cons.mp nodup).2 (by
        rw [eq,disjoint_insert_right]
        exact ⟨by simpa using (List.nodup_cons.mp nodup).1,
          by rw [List.toFinset_cons] at freshAll; exact (disjoint_insert_left.mp freshAll).2⟩) (by rw [eq',len]; exact room)
      refine ⟨q,l.trans len,r.trans eq', (edits_tri _ (remnant d a) _).trans ?_⟩
      rw [List.length_cons,Nat.mul_succ]
      omega
    have fresh : e ∉ combine gs ∨ e ∈ combine gs := em _ |>.symm
    rcases fresh with no | yes
    · have sub : out (combine gs) e.1 ⊂ out (combine gs ∪ (e::es).toFinset) e.1 := by
        refine ⟨fun y h => mem_filter.mpr ⟨mem_univ _, mem_union.mpr
          (.inl (mem_filter.mp h).2)⟩, fun le => no ?_⟩
        exact (mem_filter.mp (le (show e.2 ∈ out _ e.1 from
          mem_filter.mpr ⟨mem_univ _,mem_union.mpr (.inr (by simp))⟩))).2
      obtain ⟨q,r,c⟩ := put_spec p no ((card_lt_card sub).trans_le (room _))
      exact freshOrSkip _ q c.length.symm r (c.bound d)
    · exact False.elim (disjoint_left.mp freshAll (by simp) yes)

theorem drops_spec (es : List (V × V)) (p : Packed s gs) (nd : es.Nodup)
    (old : es.toFinset ⊆ combine gs) (d : ℕ) :
    Packed s (drops gs es) ∧ (drops gs es).length = gs.length ∧
    combine (drops gs es) = combine gs \ es.toFinset ∧
    edits (remnant d gs) (remnant d (drops gs es)) ≤ 4 * es.length := by
  induction es generalizing gs with
  | nil => simp [drops,p,edits]
  | cons e es ih =>
    obtain ⟨q,r,c⟩ := drop_spec p (old (show e ∈ (e::es).toFinset by simp))
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have sub : es.toFinset ⊆ combine (dropArc e gs) := by
      rw [r]
      intro x hx
      simp only [List.mem_toFinset] at hx
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,old (by simp [hx])⟩
    obtain ⟨b,l,a,f⟩ := ih q ht sub
    refine ⟨b,l.trans c.length,a.trans ?_, (edits_tri _ (remnant d (dropArc e gs)) _).trans ?_⟩
    · rw [r]
      ext
      simp
      grind
    · have z := c.bound d
      rw [edits_comm] at z
      rw [List.length_cons, Nat.mul_succ]
      rw [Nat.add_comm (4 * es.length)]; exact Nat.add_le_add z f

noncomputable def refresh (s : ℕ) (gs : List (Graph V)) (g : Graph V) :=
  adds s (drops gs (combine gs \ g).toList) (g \ combine gs).toList

theorem refresh_spec (g : Graph V) (p : Packed s gs)
    (room : Degree g (gs.length * s)) (d : ℕ) :
    Packed s (refresh s gs g) ∧ (refresh s gs g).length = gs.length ∧
    combine (refresh s gs g) = g ∧
    edits (remnant d gs) (remnant d (refresh s gs g)) ≤ 4 * edits (combine gs) g := by
  let a := drops gs (combine gs \ g).toList
  obtain ⟨q,l,r,f⟩ := drops_spec (combine gs \ g).toList p (nodup_toList _)
    (by rw [toList_toFinset]; exact sdiff_subset) d
  rw [toList_toFinset] at r
  have eq : combine a ∪ (g \ combine gs).toList.toFinset = g := by
    unfold a
    rw [r,toList_toFinset]
    ext
    simp only [mem_union,mem_sdiff]
    grind
  obtain ⟨b,t,y,z⟩ := adds_spec (g \ combine gs).toList q (nodup_toList _) (by
    rw [r,toList_toFinset]
    exact disjoint_left.mpr fun _ x j => (mem_sdiff.mp x).2
      (mem_sdiff.mp j).1) (by rw [eq,l]; exact room) d
  refine ⟨b,t.trans l,y.trans eq,(edits_tri _ (remnant d a) _).trans ?_⟩
  conv => rhs; unfold edits; rw [Nat.mul_add]
  rw [length_toList] at f z
  exact Nat.add_le_add f z

end DynamicSpanners
