import EpicFail.Common

noncomputable section
namespace EpicFail.Three
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {m : ℕ} {s t u v x y : V}

/-- A weaker chain restriction suffices. Forbid only outgoing blocks,
which are precisely the pairs in which the middle edge is the later one. -/
def Safe (B : Blocks V) (e : Sym2 V) (x : V) := ∀ a ∈ row B e, x ∉ a

structure ThreePath (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (s t u v : V) : Prop where
  nodup : [s,u,v,t].Nodup
  mid : s(u,v) ∈ H
  fst : s(u,s) ∈ H
  snd : s(v,t) ∈ H
  first : r s(u,s) < r s(u,v)
  second : r s(v,t) < r s(u,v)
  left : Safe B s(u,v) s
  right : Safe B s(u,v) t

theorem ThreePath.rev (p : ThreePath H r B s t u v) : ThreePath H r B t s v u := by
  have h := p.nodup
  refine ⟨by simpa using List.nodup_reverse.mpr h,?_,p.snd,p.fst,?_,?_,?_,?_⟩ <;>
    rw [Sym2.eq_swap (a := v) (b := u)]
  · exact p.mid
  · exact p.second
  · exact p.first
  · exact p.right
  · exact p.left

theorem no_same (h : Clean H r B m) (p : ThreePath H r B s t u v)
    (q : ThreePath H r B s t u y) (hr : r s(u,y) < r s(u,v)) : False := by
  have hp := p.nodup
  have hq := q.nodup
  have ne : v ≠ y := fun eq => hr.ne (by rw [eq])
  have hc := square_cycle (a := u) (b := v) (c := t) (d := y)
    (by simp at hp hq ⊢; grind)
  rw [Sym2.eq_swap (a := t) (b := y), Sym2.eq_swap (a := y) (b := u)] at hc
  have hs : ({s(u,v),s(v,t),s(y,t),s(u,y)} : Edges V) ⊆ H := by
    simp [Finset.insert_subset_iff,p.mid,p.snd,q.mid,q.snd]
  have hl := h.latest hs (Finset.mem_insert_self _ _)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]
        have h1 := p.second
        have h2 := q.second
        grind)
  obtain ⟨a,ha,hn,hn',hb⟩ := h.short (g := s(u,y)) hs hc hl card4
  have na := p.right _ hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp_all [Sym2.mem_iff]

theorem no_cross (h : Clean H r B m) (p : ThreePath H r B s t u v)
    (q : ThreePath H r B s t x u) (hr : r s(x,u) ≤ r s(u,v)) : False := by
  have hp := p.nodup
  have hc := triangle_cycle (a := u) (b := v) (c := t)
    (by simp at hp ⊢; grind)
  rw [Sym2.eq_swap (a := t) (b := u)] at hc
  have hs : ({s(u,v),s(v,t),s(u,t)} : Edges V) ⊆ H := by
    simp [Finset.insert_subset_iff,p.mid,p.snd,q.snd]
  have hl := h.latest hs (Finset.mem_insert_self _ _)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]
        have h1 := p.second
        have h2 := q.second
        grind)
  obtain ⟨a,ha,hn,hb⟩ := (h.block _ hs hc _ hl).1 (card3.trans (by decide))
  have na := p.right _ hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl <;> simp_all [Sym2.mem_iff]

/-- Lemmas 5.1–5.2 for different middle edges, with the later one on the left. -/
theorem meet (h : Clean H r B m) (p : ThreePath H r B s t u v)
    (q : ThreePath H r B s t x y) (hr : r s(x,y) < r s(u,v)) :
    u ≠ x ∧ v ≠ y ∧ u ≠ y ∧ v ≠ x ∧ s(x,y) ∈ row B s(u,v) := by
  have hr' : r s(y,x) < r s(v,u) := by
    rw [Sym2.eq_swap (a := y),Sym2.eq_swap (a := v)]; exact hr
  have n1 : u ≠ x := by rintro rfl; exact no_same h p q hr
  have n2 : v ≠ y := by rintro rfl; exact no_same h p.rev q.rev hr'
  have n3 : u ≠ y := by rintro rfl; exact no_cross h p q hr.le
  have n4 : v ≠ x := by rintro rfl; exact no_cross h p.rev q.rev hr'.le
  refine ⟨n1,n2,n3,n4,?_⟩
  have hp := p.nodup
  have hq := q.nodup
  have hc := hexagon_cycle (a := u) (b := v) (c := t) (d := y) (e := x) (f := s)
    (by simp at hp hq ⊢; grind)
  rw [Sym2.eq_swap (a := t) (b := y), Sym2.eq_swap (a := y) (b := x),
      Sym2.eq_swap (a := s) (b := u)] at hc
  have hs : ({s(u,v),s(v,t),s(y,t),s(x,y),s(x,s),s(u,s)} : Edges V) ⊆ H := by
    simp [Finset.insert_subset_iff,p.mid,p.fst,p.snd,q.mid,q.fst,q.snd]
  have hl := h.latest hs (Finset.mem_insert_self _ _)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]
        have h1 := p.second
        have h2 := q.second
        have h3 := p.first
        have h4 := q.first
        grind)
  obtain ⟨a,ha,hn,hb⟩ := (h.block _ hs hc _ hl).1 card6
  have ns := p.left _ hb
  have nt := p.right _ hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  · simp at nt
  · simp at nt
  · exact hb
  · simp at ns
  · simp at ns

end EpicFail.Three
