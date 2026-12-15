import OnlineReachabilityPreservers.InteriorHalf

/-! Shortening a return at a repeated row. A retained start and a reserved terminal yield two different shortcuts. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
structure Core (rows core : Fin p → List (Fin n)) (h : ℕ) : Prop where
  ss : ∀ i, (rows i).Nodup
  sub : ∀ i, (core i).Sublist (rows i)
  clean : NoCycle core h

def Early (b : Fin p) (l : List (Fin p)) := ∀ j ∈ l, j < b

theorem Early.tail (e : Early b (i::l)) : Early b l :=
  fun j a => e j (List.mem_cons_of_mem _ a)

theorem jump (c : Core rows core h) (r : Route core w x l)
    (nd : l.Nodup) (s : l.length ≤ h) (e : Early b l) (ib : i < b)
    (on : x ∈ core i) (step : Before rows i x y) :
    ∃ t, Route rows w y t ∧ t.Nodup ∧ Early b t ∧ t.Sublist (l ++ [i]) := by
  induction r with
  | nil =>
    exact ⟨[i],.single step,by simp,by simpa [Early] using ib,.refl _⟩
  | @cons j u v x l a rest ih =>
    obtain ⟨off,ndtail⟩ := List.nodup_cons.mp nd
    have size : l.length ≤ h := by simp only [List.length_cons] at s; omega
    by_cases eq : j = i
    · subst j
      have ux : Before core i u x := by
        by_cases same : v = x
        · exact same ▸ a
        rcases listBefore_total (paths := core) (i := i) a.2.1 on same with vx|xv
        · exact Interior.trans a vx
        exact (c.clean xv rest ndtail off size).elim
      have uy := Interior.trans (listBefore_of_sublist (c.ss i) (c.sub i) ux) step
      exact ⟨[i],.single uy,by simp,by simpa [Early] using ib,List.sublist_append_right ..⟩
    obtain ⟨t,path,one,low,sub⟩ := ih ndtail size e.tail on step
    have miss : j ∉ t := fun m =>
      (show j ∉ l ++ [i] by simp [off,eq]) (sub.subset m)
    refine ⟨j::t,.cons (listBefore_of_sublist (c.ss _) (c.sub _) a) path,
      List.nodup_cons.mpr ⟨miss,one⟩,?_,sub.cons_cons _⟩
    intro k m
    rcases List.mem_cons.mp m with rfl|q
    · exact e _ (by simp)
    exact low k q

def Tail (rows core : Fin p → List (Fin n)) (j : Fin p) (z : Fin n) :=
  ∀ u ∈ core j, Before rows j u z

theorem to_tail (c : Core rows core h) (r : Route core w x l) (nd : l.Nodup)
    (e : Early b l) (tail : Tail rows core j z) (hit : j ∈ l) :
    ∃ t, Route rows w z t ∧ t.Nodup ∧ Early b t ∧ t.Sublist l := by
  induction r with
  | nil => simp at hit
  | @cons i u v x l a rest ih =>
    obtain ⟨off,ndtail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hit with eq|m
    · subst i
      exact ⟨[j],.single (tail _ a.1),by simp,by simpa [Early] using e _ (by simp : j ∈ j::l),
        (List.nil_sublist l).cons_cons _⟩
    obtain ⟨t,path,one,low,sub⟩ := ih ndtail e.tail m
    refine ⟨i::t,.cons (listBefore_of_sublist (c.ss _) (c.sub _) a) path,
      List.nodup_cons.mpr ⟨fun h => off (sub.subset h),one⟩,?_,sub.cons_cons _⟩
    intro k mk
    rcases List.mem_cons.mp mk with rfl|q
    · exact e _ (by simp)
    exact low k q

end OnlineReachabilityPreservers.Detour.Beryl
