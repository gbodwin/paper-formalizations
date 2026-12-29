import VFTEmulators.GroupScan
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k Q : ℕ}
  (X : Input V) (f : ℕ) (g : Group V k) (a : Ask V k)

def agrees (c : Ask V k) := ∀ u, u ≠ g → ∀ h, c u h = a u h

theorem same_act {e : Sym2 V} {c : Ask V k} {s : State V}
    (eq : ∀ u, u.1 = e → c u (s.1++[e]) = a u (s.1++[e])) :
    act X f c s e = act X f a s e := by
  have r : extras c (s.1++[e]) e = extras a (s.1++[e]) e := by
    apply congrArg links
    funext x y
    simp only [fun i : Fin k => eq (e,(x,y),i) rfl]
  simp only [act,r]

theorem same_tail {c : Ask V k} (eq : agrees g a c) (l : History V)
    (free : g.1 ∉ l) (s : State V) :
    l.foldl (act X f c) s = l.foldl (act X f a) s := by
  induction l generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ne,no⟩ := not_or.mp (mt List.mem_cons.mpr free)
    rw [List.foldl_cons,List.foldl_cons,ih no]
    exact congrArg (fun a0 => es.foldl (act X f a) a0) (same_act X f a (s := s) (fun u he =>
      eq u (fun h => ne (h ▸ he)) _))

theorem single_use :
    ∃ h : History V, ∃ Y : Bool → Graph V,
      ∀ c, agrees g a c → scan X f c = Y (c g h) := by
  by_cases mem : g.1 ∈ X.order
  case neg =>
    exact ⟨[],fun _ => scan X f a,fun c eq =>
      congrArg Prod.snd (same_tail X f g a eq _ mem _)⟩
  obtain ⟨l,r,order⟩ := List.mem_iff_append.mp mem
  have nd : X.order.Nodup := (ordered X.G X.W).2.1
  rw [order] at nd
  have left : g.1 ∉ l := fun m => (List.nodup_append.mp nd).2.2 _ m _ (by simp) rfl
  have right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  let s := l.foldl (act X f a) ([],∅)
  let edit := fun z => Function.update a g (fun _ => z)
  refine ⟨s.1++[g.1],fun z => (r.foldl (act X f a) (act X f (edit z) s g.1)).2,?_⟩
  intro c eq
  rw [scan,order,List.foldl_append,List.foldl_cons,
    same_tail X f g a eq l left,same_tail X f g a eq r right]
  have step : act X f c s g.1 = act X f (edit (c g (s.1++[g.1]))) s g.1 := by
    apply same_act
    intro u _
    by_cases h : u = g
    · simp [edit,h]
    simp [edit,Function.update_of_ne h,eq u h]
  exact congrArg (fun s => (r.foldl (act X f a) s).2) step

abbrev Space (V : Type) (d k Q : ℕ) := Length.Tape V d k × Seed V k Q

def mix (b : ℕ) (r : Rule k Q) (U : Finset (Group V k)) (p : Space V d k Q) : Ask V k :=
  fun u h => if u ∈ U then quick b r p.2 u h else raw b p.1 u h

def owns (i : Fin k) (w : Idx V i.val) :=
  i = g.2.2 ∧ w.1 = g.1 ∧ w.2.toList.head? = some g.2.1.1 ∧
    w.2.toList.getLast? = some g.2.1.2

def splice (p q : Space V d k Q) : Space V d k Q :=
  (fun i w => if owns g i w then q.1 i w else p.1 i w,
    fun u => if u = g then q.2 u else p.2 u)

omit [Fintype V] in
theorem undo (p q : Space V d k Q) :
    splice g (splice g p q) (splice g q p) = p := by
  apply Prod.ext
  · funext i w
    simp only [splice];split <;> rfl
  funext u
  simp only [splice];split <;> rfl

theorem read_group (p q : Space V d k Q) (u : Group V k) (b : ℕ) (h : History V) :
    raw b (splice g p q).1 u h = if u = g then raw b q.1 u h else raw b p.1 u h := by
  have eq (w : Idx V u.2.2.val) (m : w ∈ eligible u h b) :
      owns g u.2.2 w ↔ u = g := by
    obtain ⟨_,hw,head,last,_⟩ := mem_filter.mp m
    simp only [owns,hw,head,last,Option.some.injEq]
    constructor
    · rintro ⟨a,c,l,t⟩
      exact Prod.ext c (Prod.ext (Prod.ext l t) a)
    rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  unfold raw failAll
  dsimp only [splice]
  split <;> rename_i z <;> congr 1 <;>
    apply propext <;> apply forall_congr' <;> intro w <;>
    apply forall_congr' <;> intro m <;> simp [eq w m,z]

theorem context (b : ℕ) (r : Rule k Q) (U : Finset (Group V k))
    (p q : Space V d k Q) (u : Group V k) (h : History V) :
    mix b r U (splice g p q) u h =
      if u = g then mix b r U q u h else mix b r U p u h := by
  simp only [mix,read_group]
  simp only [quick,splice]
  split_ifs <;> rfl
end
end VFTEmulators.Stream
