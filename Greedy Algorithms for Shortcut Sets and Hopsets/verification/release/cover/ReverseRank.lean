import FirstPass
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}

def flipNet (G : Net) (x y : ℕ) := G y x

structure Priority (V : List ℕ) (G : Net) (f : Labels) (p : Book) : Prop where
  reaches : ∀ a ∈ p.seen, Reaches G a (p.owner a)
  max : ∀ a ∈ p.seen, f a ≤ f (p.owner a)
  unvisited : ∀ a ∈ p.seen, ∀ b ∈ V, b∉p.seen → f b ≤ f (p.owner a)
  min : p.live≠[] → ∀ a ∈ p.seen, f p.cur ≤ f (p.owner a)
  prior : ∀ a ∈ p.past, ∀ b, G b a → b ∈ p.seen ∧ f (p.owner a) ≤ f (p.owner b)

theorem owner_old (e : x∉p.seen) (h : y∈p.seen) : (p.push x).owner y=p.owner y :=
  ite_eq_right (by rintro rfl;contradiction)
@[simp] theorem owner_now (p : Book) (x : ℕ) : (p.push x).owner x=p.root x :=
  ite_eq_left rfl

theorem Priority.push (h : Priority V G f p) (b : Bounds V p)
    (hx : x∈V) (e : x∉p.seen) (o : Origin V (flipNet G) f p x) :
    Priority V G f (p.push x) := by
  have top : Reaches G x (p.root x) ∧ f x ≤ f (p.root x) ∧
      (∀ a ∈ p.seen, f (p.root x) ≤ f (p.owner a)) ∧
      (∀ a ∈ V, a∉p.seen → f a ≤ f (p.root x)) := by
    rcases o with ⟨nil,big⟩|⟨a,l,eq,g⟩
    · rw [Book.root,ite_eq_left nil]
      exact ⟨(same_self _ _).1,le_rfl,fun y hy => h.unvisited _ hy x hx e,big⟩
    have ha : a ∈ p.live := by rw [eq];simp
    have s : a ∈ p.seen := List.mem_append_left _ ha
    have ne := List.ne_nil_of_mem ha
    rw [Book.root,ite_eq_right ne]
    have r := h.reaches _ s
    have big := h.unvisited _ s
    rw [b.active a ha] at r big
    exact ⟨(show Reaches G x a from ⟨_,.step g (.stop a)⟩).trans r,
      big x hx e,h.min ne,big⟩
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | old
    · rw [owner_now];exact top.1
    rw [owner_old e old];exact h.reaches _ old
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | old
    · rw [owner_now];exact top.2.1
    rw [owner_old e old];exact h.max _ old
  · intro a ha u hu no
    have absent : u∉p.seen := fun mem => no (List.mem_cons_of_mem _ mem)
    rcases List.mem_cons.mp ha with rfl | old
    · rw [owner_now];exact top.2.2.2 u hu absent
    rw [owner_old e old];exact h.unvisited _ old u hu absent
  · intro _ a ha
    rcases List.mem_cons.mp ha with rfl | old
    · rw [owner_now];exact le_rfl
    rw [owner_old e old];exact top.2.2.1 _ old
  intro a ha u g
  obtain ⟨hu,le⟩ := h.prior a ha u g
  rw [owner_old e hu,owner_old e (show a ∈ p.seen from List.mem_append_right _ ha)]
  exact ⟨List.mem_cons_of_mem _ hu,le⟩

theorem priority (s : Story V (flipNet G) f p) : Priority V G f p := by
  induction s with
  | empty => constructor <;> simp [Book.empty,Book.seen]
  | push prev hx e o ih => exact ih.push prev.bounds hx e o
  | @pop p x xs prev eq seen ih =>
    have u := pop_perm eq
    have ha : x ∈ p.live := by rw [eq];simp
    refine ⟨fun a h => ih.reaches a (u.mem_iff.mp h),fun a h => ih.max a (u.mem_iff.mp h),
      fun a h y hy ny => ih.unvisited _ (u.mem_iff.mp h) _ hy (fun m => ny (u.mem_iff.mpr m)),
      fun _ a h => ih.min (List.ne_nil_of_mem ha) a (u.mem_iff.mp h),?_⟩
    intro a h y g
    rw [u.mem_iff]
    rcases List.mem_cons.mp h with rfl|old
    · have v := seen y g
      change _ ∧ f (p.owner _) ≤ f (p.owner _)
      rw [prev.bounds.active _ ha];exact ⟨v,ih.min (List.ne_nil_of_mem ha) _ v⟩
    exact ih.prior _ old _ g

def completeRoot (p : Book) (x : ℕ) := if x∈p.seen then p.owner x else x

def makeReverse (r : Forest G) (s : Story V (flipNet G) r.leaveAt p)
    (nil : p.live=[]) (all : V ⊆ p.past) (ends : ∀ x y, G x y → y∈V) :
    ReverseForest r where
  root := completeRoot p
  upTo x := by
    unfold completeRoot;split
    · exact (priority s).reaches x (by assumption)
    exact (same_self _ _).1
  maximum x := by
    unfold completeRoot;split
    · exact (priority s).max x (by assumption)
    exact le_rfl
  earlier x y g := by
    have hy := all (ends x y g)
    obtain ⟨hx,le⟩ := (priority s).prior y hy x g
    have mem : y∈p.seen := by simp [Book.seen,nil,hy]
    simp only [completeRoot,ite_eq_left hx,ite_eq_left mem];exact le

end ShortcutRAM.Components
