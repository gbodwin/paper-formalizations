import Book
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}

structure Times (G : Net) (p : Book) (d e : Labels) (k : ℕ) : Prop where
  enter : ∀ x ∈ p.seen, d x < k
  leave : ∀ x ∈ p.past, d x < e x ∧ e x < k
  scan : ∀ x ∈ p.past, ∀ y, G x y → y ∈ p.seen ∧ d y < e x
  nesting : ∀ x ∈ p.seen, ∀ y ∈ p.seen, d x ≤ d y →
    (x ∈ p.past → d y < e x) → Reaches G x y ∧
      (x ∈ p.past → x=y ∨ y ∈ p.past ∧ e y < e x)
  depth : p.live.Pairwise (fun a b => d b < d a)
  rank : p.past.Pairwise (fun a b => e b < e a)

variable {d e : Labels} {k : ℕ}

theorem Times.push (t : Times G p d e k) (fresh : x∉p.seen) (o : Origin V G f p x) :
    Times G (p.push x) (modifyAt d x k) e (k+1) := by
  have old (a) (ha : a ∈ p.seen) : modifyAt d x k a = d a :=
    ite_eq_right (by rintro rfl;contradiction)
  have now : modifyAt d x k x = k := by simp [modifyAt]
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [now];omega
    rw [old _ ha];exact Nat.lt_succ_of_lt (t.enter _ ha)
  · intro a ha
    rw [old a (List.mem_append_right _ ha)]
    exact ⟨(t.leave a ha).1,Nat.lt_succ_of_lt (t.leave a ha).2⟩
  · intro a ha b g
    obtain ⟨hb,v⟩ := t.scan _ ha _ g
    rw [old b hb];exact ⟨List.mem_cons_of_mem _ hb,v⟩
  · intro a ha b hb le span
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨(same_self G _).1,fun _ => Or.inl rfl⟩
      rw [now,old _ hb] at le
      exact False.elim (Nat.not_le_of_gt (t.enter b hb) le)
    rw [old _ ha] at le
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [now] at span
      have live : a ∉ p.past := fun h => Nat.lt_asymm (span h) (t.leave a h).2
      have mem := (List.mem_append.mp ha).resolve_right live
      refine ⟨?_,fun h => False.elim (live h)⟩
      rcases o with ⟨nil,_⟩ | ⟨y,ys,ey,g⟩
      · rw [nil] at mem;contradiction
      have top : y ∈ p.seen := List.mem_append_left _ (by rw [ey];simp)
      have ord : d a ≤ d y := by
        rw [ey] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact le_rfl
        exact ((List.pairwise_cons.mp (ey ▸ t.depth : (y::ys).Pairwise
          (fun u v => d v < d u))).1 a mem).le
      exact (t.nesting a ha y top ord (fun h => False.elim (live h))).1.trans
        ⟨_,.step g (.stop _)⟩
    rw [old _ hb] at le span
    exact t.nesting _ ha _ hb le span
  · apply List.pairwise_cons.mpr
    have unchanged (a) (ha : a ∈ p.live) := old _ (List.mem_append_left p.past ha)
    refine ⟨fun a ha => ?_,t.depth.imp_of_mem ?_⟩
    · rw [now,unchanged a ha];exact t.enter _ (List.mem_append_left _ ha)
    intro a b ha hb e
    rwa [unchanged _ ha,unchanged _ hb]
  exact t.rank

theorem Times.pop (t : Times G p d e k) (b : Bounds V p) (h : p.live=x::xs)
    (all : ∀ y, G x y → y ∈ p.seen) : Times G (p.pop x xs) d (modifyAt e x k) (k+1) := by
  have perm := pop_perm h
  have hx : x ∈ p.seen := List.mem_append_left _ (by rw [h];simp)
  have no : x∉p.past := by
    have u := b.uniq
    rw [Book.seen,h,List.cons_append,List.nodup_cons] at u
    exact fun he => u.1 (List.mem_append_right _ he)
  have old (a) (ha : a ∈ p.past) : modifyAt e x k a = e a :=
    ite_eq_right (by rintro rfl;contradiction)
  have now : modifyAt e x k x = k := by simp [modifyAt]
  have dep := t.depth
  rw [h,List.pairwise_cons] at dep
  constructor
  · exact fun a ha => Nat.lt_succ_of_lt (t.enter a (perm.mem_iff.mp ha))
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [now];exact ⟨t.enter _ hx,by omega⟩
    rw [old _ ha];exact ⟨(t.leave a ha).1,Nat.lt_succ_of_lt (t.leave a ha).2⟩
  · intro a ha y g
    rw [perm.mem_iff]
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [now];exact ⟨all _ g,t.enter y (all _ g)⟩
    rw [old _ ha];exact t.scan _ ha _ g
  · intro a ha y hy le span
    have z := perm.mem_iff.mp hy
    obtain ⟨r,u⟩ := t.nesting a (perm.mem_iff.mp ha) y z le
      (fun g => by rw [←old _ g];exact span (List.mem_cons_of_mem _ g))
    refine ⟨r,fun g => ?_⟩
    rcases List.mem_cons.mp g with rfl|g
    · rw [now]
      rcases List.mem_append.mp z with l|l
      · rw [h] at l
        rcases List.mem_cons.mp l with rfl|l
        · exact Or.inl rfl
        exact False.elim (Nat.not_le_of_gt (dep.1 y l) le)
      rw [old _ l];exact Or.inr ⟨List.mem_cons_of_mem _ l,(t.leave _ l).2⟩
    rcases u g with eq|⟨mem,lt⟩
    · exact Or.inl eq
    rw [old _ g,old _ mem];exact Or.inr ⟨List.mem_cons_of_mem _ mem,lt⟩
  · exact dep.2
  apply List.pairwise_cons.mpr
  refine ⟨fun a ha => ?_,t.rank.imp_of_mem ?_⟩
  · rw [now,old _ ha];exact (t.leave _ ha).2
  intro a y ha hy u
  rwa [old _ ha,old _ hy]

theorem Story.clock (h : Story V G f p) : ∃ d e k, Times G p d e k := by
  induction h with
  | empty =>
    refine ⟨id,id,0,?_⟩
    constructor <;> simp [Book.empty,Book.seen]
  | push _ _ fresh o ih =>
    obtain ⟨_,_,_,t⟩ := ih
    exact ⟨_,_,_,t.push fresh o⟩
  | pop prev e all ih =>
    obtain ⟨_,_,_,t⟩ := ih
    exact ⟨_,_,_,t.pop prev.bounds e all⟩

end ShortcutRAM.Components
