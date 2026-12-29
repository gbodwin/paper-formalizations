import BanksProbe
import DynamicSpanners.PrefixOps
namespace DynamicSpanners.Regroup.Link.Cycle
open Finset
variable {V : Type*} [LinearOrder V]

/-- A dictionary stores the prefix and remaining elements separately.
Only the boundary and the toggled key are candidates. -/
def window (d : ℕ) (a b : Finset V) (x : V) : Finset V :=
  if x ∈ a ∨ x ∈ b then
    if h : b.Nonempty then {x,b.min' h} else {x}
  else
    if h : d < (insert x a).card then
      {x,(insert x a).max' (card_pos.mp (Nat.zero_lt_of_lt h))}
    else {x}

def changed (d : ℕ) (a b : Finset V) (x : V) :=
  if x ∈ a ∨ x ∈ b then DynamicSpanners.pull a b x else clip d (insert x a)

theorem adjacent (d : ℕ) (X : Finset V) (x : V) :
    let a := first d X
    let b := X \ a
    changed d a b x = first d (flip X x) ∧ (window d a b x).card ≤ 2 ∧
      ∀ y ∉ window d a b x, (y ∈ a ↔ y ∈ changed d a b x) := by
  intro a b
  have eq : x ∈ a ∨ x ∈ b ↔ x ∈ X := by
    unfold b;rw [mem_sdiff];exact ⟨fun h => h.elim (fun a => first_sub d X a) And.left,fun h => or_iff_not_imp_left.mpr (fun k => ⟨h,k⟩)⟩
  constructor
  · unfold changed flip
    simp only [eq]
    split
    · exact pull_correct ..
    · exact push_correct ..
  · constructor
    · unfold window
      split_ifs <;> first | exact (card_insert_le ..).trans (by rw [card_singleton]) | simp
    · intro y
      unfold window changed
      split
      · unfold DynamicSpanners.pull
        split_ifs <;> simp only [mem_insert,mem_erase,mem_singleton] <;> grind
      · unfold clip
        split_ifs <;> simp only [mem_insert,mem_erase,mem_singleton] <;> grind

def delta (d : ℕ) (X : Finset V) (x u : V) :=
  let a := first d X
  let b := X \ a
  let c := changed d a b x
  addr u ((window d a b x).filter fun y => (y ∈ a ∧ y ∉ c) ∨ (y ∈ c ∧ y ∉ a))

theorem delta_ok (d : ℕ) (X : Finset V) (x u : V) :
    delta d X x u = diff (addr u (first d X)) (addr u (first d (flip X x))) := by
  obtain ⟨q,_,p⟩ := adjacent d X x
  ext ⟨v,y⟩
  simp only [delta,diff,addr,mem_union,mem_sdiff,mem_image,mem_filter,Prod.mk.injEq]
  by_cases w : y ∈ window d (first d X) (X \ first d X) x
  · simp [w,q];grind
  · specialize p y w
    rw [q] at p
    simp [w,p]

variable [Fintype V]
def due (d : ℕ) (K : ℕ) (s : Bank V) (e : Edge V) :=
  reason (first d) (s.view K) e

theorem due_ok (d K : ℕ) (s : Bank V) (e : Edge V) :
    due d K s e = true ↔ e ∈ residual d (s.book K) := by
  rw [due,reason_ok _ (first_sub d),←rem_eq];rfl

def localPlan (K d : ℕ) (s : Bank V) (e : Edge V) :=
  let z := edit K s e
  ordered ((candidates d (s.view K) z.2).filter fun a => due d K s a ≠ due d K z.1 a)

theorem local_eq (K d : ℕ) (s : Bank V) (e : Edge V) : localPlan K d s e = plan K d s e := by
  unfold localPlan plan
  apply congrArg ordered
  ext a
  simp only [mem_filter,diff,mem_union,mem_sdiff,←due_ok]
  cases due d K s a <;> cases due d K (edit K s e).1 a <;> simp

/-- One record per arc edit, row operation or pad. Two candidate
membership probes per screening key. One child dispatch per planned arc. -/
def masterWork (K d : ℕ) (s : Master V) (e : Edge V) :=
  let p := edit K s.1 e
  1 + p.2.length + 2*(candidates d (s.1.view K) p.2).card +
    (localPlan K d s.1 e).length + (dispatch K d s e).2.length

theorem master_bound {K d : ℕ} (hp : 0<K) {s : Master V} (h : Aligned K d s) (e : Edge V) :
    masterWork K d s e ≤ 139 := by
  have a := (edit_ok hp h.1 e).2.2.1
  obtain ⟨b,_,c⟩ := plan_ok d hp h.1 e
  have l := (dispatch_ok hp h e).2.2.1
  dsimp only [masterWork]
  rw [local_eq];omega

end DynamicSpanners.Regroup.Link.Cycle
