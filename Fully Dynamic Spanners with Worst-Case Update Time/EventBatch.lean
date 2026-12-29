import EventRoute
namespace DynamicSpanners.Events
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def order (g : Graph V) : List (Edge V) :=
  ((g.image (toLex : V × V → V ×ₗ V)).sort).map ofLex

omit [Fintype V] in
theorem order_ok (g : Graph V) :
    (order g).Nodup ∧ (order g).toFinset = g ∧ (order g).length = g.card := by
  have n : (order g).Nodup := List.Nodup.map (fun _ _ h => congrArg toLex h)
    (sort_nodup _ _)
  have s : (order g).toFinset = g := by
    ext ⟨u,v⟩
    simp [order]
  exact ⟨n,s,(List.toFinset_card_of_nodup n).symm.trans (congrArg Finset.card s)⟩

def script (m p : Graph V) :=
  (order m).map (false, ·) ++ (order p).map (true, ·)

def Safe (D : ℕ) (h : Graph V) (g : Graph V) : List (Bool × Edge V) → Prop
  | [] => g = h
  | (b,e)::xs => legal b e g ∧ Degree (edit b e g) D ∧ Safe D h (edit b e g) xs

theorem lower {g h : Graph V} {D : ℕ} (b : Degree h D) (sub : g ⊆ h) : Degree g D := by
  intro x
  exact le_trans (card_le_card (show out g x ⊆ out h x from
    fun _ m => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp m).2⟩)) (b x)

theorem adding {g h : Graph V} {D : ℕ} (b : Degree h D) (xs : List (Edge V))
    (nd : xs.Nodup) (no : Disjoint g xs.toFinset) (eq : g ∪ xs.toFinset = h) :
    Safe D h g (xs.map (true, ·)) := by
  induction xs generalizing g with
  | nil => simpa [Safe] using eq
  | cons e xs ih =>
    rw [List.toFinset_cons,disjoint_insert_right] at no
    rw [List.toFinset_cons,union_insert,← insert_union] at eq
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,Safe]
    exact ⟨no.1,lower b (by change insert e g ⊆ h; rw [← eq]; exact subset_union_left),
      ih n (disjoint_insert_left.mpr ⟨by simpa using ne,no.2⟩) eq⟩

theorem deleting {g h : Graph V} {D : ℕ} (b : Degree g D) (xs : List (Edge V))
    (nd : xs.Nodup) (old : xs.toFinset ⊆ g) (ys : List (Bool × Edge V))
    (tail : Safe D h (g \ xs.toFinset) ys) :
    Safe D h g (xs.map (false, ·) ++ ys) := by
  induction xs generalizing g with
  | nil => simpa using tail
  | cons e xs ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have sub : xs.toFinset ⊆ g.erase e := by
      intro f hf
      exact mem_erase.mpr ⟨by rintro rfl; exact ne (List.mem_toFinset.mp hf),
        old (by simp [List.mem_toFinset.mp hf])⟩
    have eq : g \ (e::xs).toFinset = g.erase e \ xs.toFinset := by ext; simp; grind
    rw [eq] at tail
    have a := lower b (erase_subset e g)
    rw [List.map_cons,List.cons_append,Safe]
    exact ⟨old (by simp),a,ih a n sub tail⟩

theorem safe_script {D : ℕ} {g h : Graph V} (a : Degree g D) (b : Degree h D) :
    Safe D h g (script (g \ h) (h \ g)) := by
  unfold script
  apply deleting a _ (order_ok _).1 (by rw [(order_ok _).2.1]; exact sdiff_subset)
  apply adding b _ (order_ok _).1
  · rw [(order_ok _).2.1,(order_ok _).2.1]
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_sdiff.mp x).1
  · rw [(order_ok _).2.1,(order_ok _).2.1]
    ext
    simp only [mem_union,mem_sdiff]
    tauto

structure Result (α : Type*) where
  state : α
  calls : ℕ
  work : ℕ

variable {α : Type*}

def many (f : α → Bool → Edge V → Result α) (a : α) :
    List (Bool × Edge V) → Result α
  | [] => ⟨a,0,0⟩
  | (b,e)::xs =>
    let one := f a b e
    let r := many f one.state xs
    ⟨r.state,one.calls+r.calls,one.work+r.work⟩

def Step (p : Plan) (D F U : ℕ)
    (f : Plan.State V p → Bool → Edge V → Result (Plan.State V p)) : Prop :=
  ∀ q b e, p.Valid q → Degree (p.input q) D → legal b e (p.input q) →
    Degree (edit b e (p.input q)) D →
    let z := f q b e
    p.Valid z.state ∧ p.input z.state = edit b e (p.input q) ∧
    z.calls ≤ F ∧ z.work ≤ U*z.calls

theorem batch {p : Plan} {D F U : ℕ}
    {f : Plan.State V p → Bool → Edge V → Result (Plan.State V p)}
    (step : Step p D F U f) (q : Plan.State V p) (xs : List (Bool × Edge V)) (h : Graph V)
    (v : p.Valid q) (old : Degree (p.input q) D) (ok : Safe D h (p.input q) xs) :
    let z := many f q xs
    p.Valid z.state ∧ p.input z.state = h ∧ z.calls ≤ F*xs.length ∧ z.work ≤ U*z.calls := by
  induction xs generalizing q with
  | nil => exact ⟨v,ok,Nat.zero_le _,Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨l,n,t⟩ := ok
    obtain ⟨w,eq,k,c⟩ := step q b e v old l n
    rw [← eq] at n t
    obtain ⟨u,a,i,j⟩ := ih _ w n t
    simp only [many,List.length_cons,Nat.mul_succ,Nat.mul_add]
    exact ⟨u,a,(Nat.add_le_add k i).trans (Nat.add_comm ..).le,Nat.add_le_add c j⟩
end DynamicSpanners.Events
