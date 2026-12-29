import RunPass
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

theorem passes (d : Domain c V k) (seeds : xs ⊆ V) (all : V ⊆ xs)
    (rank : xs.Pairwise (fun a b => f b ≤ f a)) (low : xs.length ≤ 2*k)
    {A : Adj} (pool : Pool V G k A) (ends : ∀ x y, G x y → y∈V)
    (mem : Layout rev k (pic m) ⟨.empty,xs,A⟩) :
    ∃ v : State, Story V G f v.log ∧ v.log.live=[] ∧ V ⊆ v.log.past ∧
      Layout rev k (pic (act c (walk rev) m)) v := by
  have ok : Good V G f ⟨.empty,xs,A⟩ :=
    ⟨.empty,seeds,rank,fun _ h _ => all h,
      fun i y h => (pool.1 i y).mp h,fun i y h => Or.inr ((pool.1 i y).mpr h),
      by simp [Book.empty],ends⟩
  have fee : weight V ⟨.empty,xs,A⟩ ≤ 5*k := by
    have := d.cap
    simp only [weight,pool.2,Book.empty,List.length_nil];omega
  obtain ⟨v,h,nil,done⟩ := drain ⟨ok,mem,low⟩ d fee
  refine ⟨v,h.good.run,nil,?_,h.lay⟩
  intro a ha
  by_contra missing
  have e := h.good.todo a ha (by simp [Book.seen,nil,missing])
  rw [done] at e;exact List.not_mem_nil e

theorem emptyStack {B : Labels} : Stack B [] := by
  intro i hi;simp at hi

theorem emptyOut (h : M.r8=0) : Wrote M [] := ⟨h,by intro i hi;simp at hi⟩

theorem first_dfs (d : Domain c (flatList es) es.length) (h : Ready n l es es (pic m)) :
    ∃ (r : Forest (Raw es)) (xs : List ℕ),
      xs ⊆ flatList es ∧ flatList es ⊆ xs ∧ xs.length≤2*es.length ∧
      xs.Pairwise (fun a b => r.leaveAt b≤r.leaveAt a) ∧
      (pic (act c (walk false) m)).r2=0 ∧ (pic (act c (walk false) m)).r4=xs.length ∧
      Stack (pic (act c (walk false) m)).b9 xs := by
  obtain ⟨A,links,pool⟩ := h.forward
  have z := h.zero
  have mem : Layout false es.length (pic m) ⟨.empty,flatList es,A⟩ := by
    refine ⟨h.input.2.2.1,z.stack,emptyStack,?_,links,fun _ => ⟨?_,?_,z.done,emptyStack⟩,
      fun e => by contradiction⟩
    · simp [Pic.marks,z.mark,Book.empty,Book.seen]
    · simp [z.seed]
    rw [z.seed];exact h.input.2.2.2
  have ord : (flatList es).Pairwise (fun _ _ => (0:ℕ)≤0) := by
    suffices ∀ ys : List ℕ, ys.Pairwise (fun _ _ => (0:ℕ)≤0) from this _
    intro ys;induction ys with
    | nil => exact .nil
    | cons a b ih => exact .cons (fun _ _ => le_rfl) ih
  obtain ⟨v,s,nil,all,state⟩ := passes (f:=fun _ => 0) d (List.Subset.refl _) (List.Subset.refl _)
    ord d.cap pool (fun _ _ e => (end_mem e).2) mem
  obtain ⟨r,sorted⟩ := first_pass s nil all (fun _ _ e => (end_mem e).1)
  have sub : v.log.past ⊆ flatList es := fun _ h => s.bounds.sub (List.mem_append_right _ h)
  have le := s.bounds.uniq.length_le_of_subset s.bounds.sub
  rw [Book.seen,nil,List.nil_append,flat_length] at le
  exact ⟨r,v.log.past,sub,all,le,sorted.imp (fun h => h.le),
    by rw [state.height,nil];rfl,(state.forward rfl).2.2⟩

end ShortcutRAM.Components
