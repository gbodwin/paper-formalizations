import Spanning.LevelCover

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

theorem missed_live (v : Vertex n) :
    pick p (stop p v) (start p (stop p v)) v = none := by
  have h := after_stop p v
  have a : start p (stop p v) v ≠ none := active p le_rfl
  rw [start,advance,ite_eq_right a] at h
  split at h
  · contradiction
  cases e : pick p (stop p v) (start p (stop p v)) v with
  | none => rfl
  | some w =>
    rw [e,Option.bind_some] at h
    have t := (first p e).2
    simp [live,h] at t

def pool (t : ℕ) (v : Vertex n) :=
  I.neighbors v |>.toFinset.filter (fun w => live p t (start p t) w)

def marked (t : ℕ) (v : Vertex n) :=
  (near p t v).filter (fun c => chosen p t c)

theorem marked_le (t : ℕ) (v : Vertex n) :
    (marked p t v).card ≤ (pool p t v).card := by
  let name := fun w => (start p t w).getD w
  apply le_trans _ (card_image_le (f := name) (s := pool p t v))
  apply card_le_card
  intro c h
  obtain ⟨q,sel⟩ := mem_filter.mp h
  obtain ⟨w,m⟩ := (mem_filter.mp q).2.2
  obtain ⟨r,g⟩ := mem_filter.mp m
  have e := mem_group.mp r
  refine mem_image.mpr ⟨w,mem_filter.mpr ⟨?_,?_⟩,by simp [name,e]⟩
  · exact List.mem_toFinset.mpr ((I.exactList ..).mpr g)
  · exact (live_eq p e).trans sel

theorem missed_pool (v w : Vertex n) (a : w ∈ p.sample (stop p v) v) :
    w ∉ pool p (stop p v) v := by
  intro e
  have q := (mem_filter.mp e).2
  have h := List.find?_eq_none.mp (missed_live p v) w a
  simp [q] at h

def survivors (t : ℕ) :=
  (univ : Finset (Vertex n)).filter fun c => ∀ j < t, p.selected j c = true

theorem survived {v c : Vertex n} {t : ℕ} (e : start p t v = some c) :
    c ∈ survivors p t := by
  induction t generalizing v with
  | zero => simp [survivors]
  | succ t ih =>
    obtain ⟨w,h⟩ := previous p e
    have earlier := (mem_filter.mp (ih h)).2
    have yes := (parent p e).1
    simp only [chosen,Bool.and_eq_true,decide_eq_true_eq] at yes
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j lt
    by_cases z : j = t
    · exact z.symm ▸ yes.2
    · exact earlier j (by omega)

theorem near_survivors (t : ℕ) (v : Vertex n) :
    near p t v ⊆ survivors p t := by
  intro c e
  obtain ⟨w,m⟩ := (mem_filter.mp e).2.2
  exact survived p (mem_group.mp (mem_filter.mp m).1)

end Spanning.Levels
