import Classification
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace ShortcutRAM.Components
abbrev Edge := ℕ × ℕ
abbrev Net := ℕ → ℕ → Prop
abbrev Labels := ℕ → ℕ

def modifyAt {α : Type} (f : ℕ → α) (x : ℕ) (v : α) := fun y => if x=y then v else f y

structure Book where
  live : List ℕ
  past : List ℕ
  cur : ℕ
  owner : Labels
  tip : Labels
  order : Labels
  edges : List Edge

def Book.empty : Book := ⟨[],[],0,fun _ => 0,fun _ => 0,fun _ => 0,[]⟩
def Book.seen (p : Book) := p.live ++ p.past
def Book.root (p : Book) (x : ℕ) := if p.live=[] then x else p.cur
def Book.push (p : Book) (x : ℕ) : Book :=
  let r := p.root x
  ⟨x::p.live,p.past,r,modifyAt p.owner x r,modifyAt p.tip r x,
    modifyAt p.order x p.seen.length,
    if p.live=[] then p.edges else p.edges++[(p.tip p.cur,x)]⟩
def Book.visit (p : Book) (x : ℕ) := if x ∈ p.seen then p else p.push x
def Book.pop (p : Book) (x : ℕ) (xs : List ℕ) : Book :=
  {p with live := xs, past := x::p.past}

variable {G : Net} {V : List ℕ} {f : Labels} {p : Book} {x y : ℕ} {xs : List ℕ}

@[simp] theorem push_seen (p : Book) (x : ℕ) : (p.push x).seen = x::p.seen := rfl

theorem pop_perm (h : p.live=x::xs) : (p.pop x xs).seen.Perm p.seen := by
  simp only [Book.seen,Book.pop,h,List.cons_append]
  exact List.perm_middle

theorem visit_seen (p : Book) (x y : ℕ) : y ∈ (p.visit x).seen ↔ y=x ∨ y ∈ p.seen := by
  unfold Book.visit
  split
  · rename_i h;exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
  simp

def Origin (V : List ℕ) (G : Net) (f : Labels) (p : Book) (x : ℕ) :=
  (p.live=[] ∧ ∀ y ∈ V, y ∉ p.seen → f y ≤ f x) ∨
  ∃ y ys, p.live=y::ys ∧ G y x

inductive Story (V : List ℕ) (G : Net) (f : Labels) : Book → Prop
  | empty : Story V G f .empty
  | push {p : Book} {x : ℕ} : Story V G f p → x ∈ V → x ∉ p.seen → Origin V G f p x →
      Story V G f (p.push x)
  | pop {p : Book} {x : ℕ} {xs : List ℕ} : Story V G f p → p.live=x::xs →
      (∀ y, G x y → y ∈ p.seen) → Story V G f (p.pop x xs)

theorem Story.visit (h : Story V G f p) (hx : x∈V) (o : Origin V G f p x) :
    Story V G f (p.visit x) := by
  unfold Book.visit;split
  · exact h
  exact .push h hx (by assumption) o

structure Bounds (V : List ℕ) (p : Book) : Prop where
  uniq : p.seen.Nodup
  sub : p.seen ⊆ V
  owner : ∀ x ∈ p.seen, p.owner x ∈ p.seen
  tip : ∀ x ∈ p.seen, p.tip (p.owner x) ∈ p.seen
  active : ∀ x ∈ p.live, p.owner x=p.cur
  count : p.edges.length ≤ p.seen.length
  good : ∀ e ∈ p.edges, e.1∈V ∧ e.2∈V

theorem Bounds.current (b : Bounds V p) (h : p.live≠[]) :
    p.cur ∈ p.seen ∧ p.tip p.cur ∈ p.seen := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
  have s : z ∈ p.seen := List.mem_append_left _ hz
  rw [←b.active z hz]
  exact ⟨b.owner z s,b.tip z s⟩

theorem Story.bounds (h : Story V G f p) : Bounds V p := by
  induction h with
  | empty => constructor <;> simp [Book.seen,Book.empty]
  | @push p x _ hx fresh _ b =>
    have own : p.root x ∈ (p.push x).seen := by
      rw [push_seen,List.mem_cons,Book.root];split
      · exact Or.inl rfl
      exact Or.inr (b.current (by assumption)).1
    constructor
    · exact List.nodup_cons.mpr ⟨fresh,b.uniq⟩
    · intro a e;rcases List.mem_cons.mp e with rfl|e
      · exact hx
      exact b.sub e
    · intro a e
      rcases List.mem_cons.mp e with rfl|e
      · simpa [Book.push,modifyAt,Book.seen] using own
      have ne : x ≠ a := by rintro rfl;contradiction
      rw [push_seen]
      apply List.mem_cons_of_mem
      simp only [Book.push,modifyAt,ite_eq_right ne]
      exact b.owner a e
    · intro a e
      rw [push_seen,List.mem_cons] at e ⊢
      change modifyAt p.tip (p.root x) x (modifyAt p.owner x (p.root x) a) = x ∨ _
      by_cases ne : x=a
      · subst a;left;simp [modifyAt]
      have g := b.tip a (e.resolve_left (Ne.symm ne))
      simp only [Book.push,modifyAt,ite_eq_right ne]
      split
      · exact Or.inl rfl
      exact Or.inr g
    · intro a e
      change modifyAt p.owner x (p.root x) a = p.root x
      unfold modifyAt;split
      · rfl
      rename_i ne
      have ha := (List.mem_cons.mp e).resolve_left (Ne.symm ne)
      rw [b.active a ha,Book.root,ite_eq_right (List.ne_nil_of_mem ha)]
    · have := b.count
      rw [push_seen,List.length_cons]
      simp only [Book.push];split <;> simp <;> omega
    · intro e he
      simp only [Book.push] at he
      split at he
      · exact b.good _ he
      rename_i ne
      rcases List.mem_append.mp he with hh|hh
      · exact b.good _ hh
      obtain rfl := List.mem_singleton.mp hh
      exact ⟨b.sub (b.current ne).2,hx⟩
  | @pop p x xs _ e _ b =>
    have eq := pop_perm e
    exact ⟨eq.nodup_iff.mpr b.uniq,fun _ a => b.sub (eq.mem_iff.mp a),
      fun y a => eq.mem_iff.mpr (b.owner y (eq.mem_iff.mp a)),
      fun y a => eq.mem_iff.mpr (b.tip y (eq.mem_iff.mp a)),
      fun y a => b.active y (by rw [e];exact List.mem_cons_of_mem _ a),
      by rw [eq.length_eq];exact b.count,b.good⟩

end ShortcutRAM.Components
