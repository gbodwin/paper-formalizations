import ShortcutComm.Graph
import ShortcutComm.Protocol

/-! The capped longest-path invariant of §§4.3.2–4.3.4.
The semantic statements count unmarked vertices, not edges. -/

namespace ShortcutComm
namespace Labels

noncomputable section
variable {V : Type} {A B G : Graph V} {x y z : V} {xs : List V}

/-- A path has a root and a possibly empty list of further vertices. -/
inductive Route (G : Graph V) : V → List V → Prop where
  | stop (x : V) : Route G x []
  | step {x y : V} {ys : List V} (e : G x y) (rest : Route G y ys) : Route G x (y :: ys)

theorem Route.forward (h : Route G x xs) (hz : z ∈ x :: xs) : Reach G x z := by
  induction h with
  | stop => simp at hz; subst z; exact .refl _
  | step e _ ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z; exact .refl _
    · exact (Reach.edge e).trans (ih hm)

theorem Route.simple (h : Route G x xs) (hg : DAG G) : (x :: xs).Nodup := by
  induction h with
  | stop => simp
  | step e rest ih =>
    exact List.nodup_cons.mpr ⟨fun hm => hg e (rest.forward hm), ih⟩

variable [Fintype V]

open Classical in
def future (G : Graph V) (x : V) := Finset.univ.filter (Reach G x)

theorem mem_future : y ∈ future G x ↔ Reach G x y := by
  simp [future]

theorem future_lt (hg : DAG G) (e : G x y) : (future G y).card < (future G x).card := by
  apply Finset.card_lt_card
  constructor
  · exact fun _ hz => mem_future.mpr ((Reach.edge e).trans (mem_future.mp hz))
  · exact fun h => hg e (mem_future.mp (h (mem_future.mpr (.refl _))))

abbrev Lab (V : Type) := V → ℕ
abbrev Tables (V : Type) := Lab V × Lab V

def combined (t : Tables V) : Lab V := fun x => max (t.1 x) (t.2 x)

open Classical in
def succs (G : Graph V) (x : V) := Finset.univ.filter (G x)

theorem mem_succs : y ∈ succs G x ↔ G x y := by simp [succs]

def best (G : Graph V) (l : Lab V) (x : V) : ℕ := (succs G x).sup l

theorem best_mono {l k : Lab V} (hle : l ≤ k) (G : Graph V) (x : V) :
    best G l x ≤ best G k x :=
  Finset.sup_le fun y hy => le_trans (hle y) (Finset.le_sup hy)

theorem best_edge {l : Lab V} (e : G x y) : l y ≤ best G l x :=
  Finset.le_sup (mem_succs.mpr e)

theorem best_attained (G : Graph V) (l : Lab V) (x : V) :
    (∀ y, ¬ G x y) ∧ best G l x = 0 ∨ ∃ y, G x y ∧ best G l x = l y := by
  by_cases h : (succs G x).Nonempty
  · obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup _ h l
    exact Or.inr ⟨y, mem_succs.mp hy, hmax⟩
  · have hs := Finset.not_nonempty_iff_eq_empty.mp h
    exact Or.inl ⟨fun y hy => h ⟨y,mem_succs.mpr hy⟩, by simp [best,hs]⟩

theorem best_union (A B : Graph V) (l : Lab V) (x : V) :
    best (A ⊔ B) l x = max (best A l x) (best B l x) := by
  apply Nat.le_antisymm
  · refine Finset.sup_le fun y hy => ?_
    rcases mem_succs.mp hy with e | e
    · exact le_trans (best_edge e) (Nat.le_max_left _ _)
    · exact le_trans (best_edge e) (Nat.le_max_right _ _)
  · exact Nat.max_le.mpr
      ⟨Finset.sup_le fun y hy => best_edge (G := A ⊔ B) (Or.inl (mem_succs.mp hy)),
       Finset.sup_le fun y hy => best_edge (G := A ⊔ B) (Or.inr (mem_succs.mp hy))⟩

variable [DecidableEq V] {M N : Finset V} {D d k : ℕ} {l : Lab V} {t : Tables V}

def point (M : Finset V) (x : V) := if x ∈ M then 0 else 1

def fresh (M : Finset V) (p : List V) := p.filter fun x => decide (x ∉ M)

omit [Fintype V] in
theorem fresh_cons (M : Finset V) (x : V) (xs : List V) :
    (fresh M (x :: xs)).length = point M x + (fresh M xs).length := by
  by_cases h : x ∈ M <;> simp [fresh, point, h, Nat.add_comm]

def rule (G : Graph V) (M : Finset V) (D : ℕ) (l : Lab V) : Lab V :=
  fun x => min D (point M x + best G l x)

def Fixed (G : Graph V) (M : Finset V) (D : ℕ) (l : Lab V) : Prop := l = rule G M D l

def Stable (A B : Graph V) (M : Finset V) (D : ℕ) (t : Tables V) : Prop :=
  t.1 = rule A M D (combined t) ∧ t.2 = rule B M D (combined t)

theorem Stable.fixed (h : Stable A B M D t) : Fixed (A ⊔ B) M D (combined t) := by
  funext x
  have ha : t.1 x = _ := congrFun h.1 x
  have hb : t.2 x = _ := congrFun h.2 x
  simp only [rule, best_union] at ha hb ⊢
  change max (t.1 x) (t.2 x) = _
  omega

theorem rule_mono (G : Graph V) {l l' : Lab V} (hl : l ≤ l') (hm : M ⊆ N) :
    rule G N D l ≤ rule G M D l' := by
  intro x
  have h : point N x ≤ point M x := by
    by_cases hx : x ∈ M
    · simp [point, hx, hm hx]
    · simp [point, hx]; split <;> omega
  exact min_le_min le_rfl (Nat.add_le_add h (best_mono hl G x))

theorem Fixed.eq (h : Fixed G M D l) (x : V) : l x = min D (point M x + best G l x) :=
  congrFun h x

theorem Fixed.bounded (h : Fixed G M D l) (x : V) : l x ≤ D := by
  rw [h.eq x]
  exact Nat.min_le_left _ _

theorem Fixed.upper (h : Fixed G M D l) (p : Route G x xs) :
    min D (fresh M (x :: xs)).length ≤ l x := by
  induction p with
  | stop x =>
    rw [h.eq x, fresh_cons]
    have : (fresh M []).length = 0 := rfl
    omega
  | @step x y ys e p ih =>
    rw [fresh_cons, h.eq x]
    have := best_edge (l := l) e
    omega

/-- Starting at any vertex, a maximizing successor sequence attains
the capped label. Zero-gain steps through marked vertices use acyclicity. -/
theorem Fixed.witness (h : Fixed G M D l) (hg : DAG G) (x : V) :
    ∃ xs, Route G x xs ∧ l x ≤ (fresh M (x :: xs)).length := by
  generalize hr : (future G x).card = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    rcases best_attained G l x with ⟨_,hzero⟩ | ⟨y,e,hy⟩
    · refine ⟨[], .stop _, ?_⟩
      rw [fresh_cons, h.eq x, hzero]
      omega
    · obtain ⟨ys, py, bh⟩ := ih (future G y).card (hr ▸ future_lt hg e) y rfl
      refine ⟨y :: ys, .step e py, ?_⟩
      rw [fresh_cons, h.eq x, hy]
      omega

/-- Claims 18 and 20, with any set of marked vertices, including the empty one. -/
theorem Fixed.threshold (h : Fixed G M D l) (hg : DAG G) (x : V) (hk : k ≤ D) :
    k ≤ l x ↔ ∃ xs, Route G x xs ∧ k ≤ (fresh M (x :: xs)).length := by
  constructor
  · intro hkl
    obtain ⟨xs, p, hw⟩ := h.witness hg x
    exact ⟨xs, p, le_trans hkl hw⟩
  · rintro ⟨xs,p,hw⟩
    exact le_trans (Nat.le_min.mpr ⟨hk,hw⟩) (h.upper p)

/-- Lemma 21 in integer form, including odd D. -/
theorem no_path (h : Fixed G M D l) (small : ∀ x, 2 * l x < D)
    (p : Route G x xs) : 2 * (fresh M (x :: xs)).length < D := by
  have hb := h.upper p
  have hs := small x
  omega

end
end Labels
end ShortcutComm
