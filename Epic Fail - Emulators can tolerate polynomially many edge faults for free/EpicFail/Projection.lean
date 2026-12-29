import EpicFail.Reduction
import EpicFail.Lower

noncomputable section
open scoped ENNReal
namespace EpicFail.Odd
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {E C : Edges V}
  {A : Edges W} {e : Sym2 V} {x y : V}

/-- Reachability expressed by the existence of some costed walk. -/
def Reach (E : Edges V) (x y : V) := ∃ c, Route E (fun _ => 0) x y c

omit [DecidableEq V] in
theorem reach_from_zero (h : dist E (fun _ => 0) x y = 0) : Reach E x y := by
  by_contra hn
  have high : ∞ ≤ dist E (fun _ => 0) x y := le_dist fun c hc => (hn ⟨c,hc⟩).elim
  rw [h] at high
  simp at high

omit [DecidableEq V] [DecidableEq W] in
theorem Reach.map (h : Reach E x y) (π : V → W) (hs : ∀ a ∈ E, Sym2.map π a ∈ A) :
    Reach A (π x) (π y) := by
  obtain ⟨_,p⟩ := h
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | step he _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.step (by simpa using hs _ he) q⟩

omit [DecidableEq V] in
theorem Reach.walk (h : Reach E x y) (simple : ∀ x, s(x,x) ∉ E) :
    ∃ p : (SimpleGraph.completeGraph V).Walk x y, ∀ a ∈ p.edges, a ∈ E := by
  obtain ⟨_,p⟩ := h
  induction p with
  | nil => exact ⟨.nil,by simp⟩
  | @step u v z _ he _ ih =>
    obtain ⟨q,hq⟩ := ih
    have adj : (SimpleGraph.completeGraph V).Adj u v := by
      change u ≠ v
      rintro rfl
      exact simple _ he
    exact ⟨.cons adj q,by simpa using And.intro he hq⟩

theorem cycle_of_reach (simple : ∀ x, s(x,x) ∉ E) (he : s(x,y) ∈ E)
    (hr : Reach (E.erase s(x,y)) x y) :
    ∃ D ⊆ E, Cycle D ∧ s(x,y) ∈ D := by
  obtain ⟨p,hp⟩ := hr.walk (fun a ha => simple a (Finset.mem_erase.mp ha).2)
  have adj : (SimpleGraph.completeGraph V).Adj y x := by
    change y ≠ x
    rintro rfl
    exact simple _ he
  have safe : ∀ a ∈ p.bypass.edges, a ≠ s(x,y) ∧ a ∈ E :=
    fun a ha => Finset.mem_erase.mp (hp a (p.edges_bypass_subset_edges ha))
  have ne : s(y,x) ∉ p.bypass.edges := by
    rw [Sym2.eq_swap]
    exact fun h => (safe _ h).1 rfl
  refine ⟨_,?_,⟨_,_,.cons adj p.bypass,(SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath,ne⟩,rfl⟩,?_⟩
  · intro a ha
    rw [SimpleGraph.Walk.edges_cons,List.mem_toFinset,List.mem_cons,Sym2.eq_swap (a := y)] at ha
    exact ha.elim (fun eq => eq.symm ▸ he) (fun h => (safe _ h).2)
  · rw [SimpleGraph.Walk.edges_cons,List.mem_toFinset,List.mem_cons,Sym2.eq_swap (a := y)]
    exact .inl rfl

/-- A split-graph cycle can project to a closed trail. Extract a simple
subcycle through the specified edge, without assuming all vertices survive distinctly. -/
theorem project_cycle (π : V → W) (hc : Cycle C) (he : e ∈ C)
    (hi : Set.InjOn (Sym2.map π) (C : Set (Sym2 V)))
    (simple : ∀ z, s(z,z) ∉ C.image (Sym2.map π)) :
    ∃ D ⊆ C.image (Sym2.map π), Cycle D ∧ Sym2.map π e ∈ D := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.map_mk]
    refine cycle_of_reach simple (Finset.mem_image.mpr ⟨_,he,rfl⟩) ?_
    have hr : Reach (C.erase s(x,y)) x y := by
      apply reach_from_zero
      have hb := hc.bypass (w := fun _ => 0) he (Finset.Subset.refl _)
      simpa using hb
    refine hr.map π ?_
    intro a ha
    obtain ⟨ne,ha'⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_erase.mpr ⟨fun eq => ne (hi ha' he eq),Finset.mem_image.mpr ⟨_,ha',rfl⟩⟩


def lifted (B : Blocks V) (lift : Sym2 V → Sym2 W) : Blocks W :=
  B.image fun p => (lift p.1,lift p.2)

variable {π : W → V} {lift : Sym2 V → Sym2 W} {B : Blocks V}
  {r : Sym2 V → ℕ} {k : ℕ}

omit [DecidableEq V] [DecidableEq W] in
theorem lift_inj (h : ∀ e ∈ E, Sym2.map π (lift e) = e) :
    Set.InjOn lift (E : Set (Sym2 V)) := by
  intro a ha b hb eq
  exact (h a ha).symm.trans ((congrArg (Sym2.map π) eq).trans (h b hb))

omit [DecidableEq V] in
theorem project_inj (h : ∀ e ∈ E, Sym2.map π (lift e) = e) :
    Set.InjOn (Sym2.map π) (↑(E.image lift) : Set (Sym2 W)) := by
  intro a ha b hb eq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  rw [h x hx,h y hy] at eq
  exact congrArg lift eq

theorem lift_double (simple : ∀ x, s(x,x) ∉ E)
    (h : ∀ e ∈ E, Sym2.map π (lift e) = e) (hd : Double E r k B) :
    Double (E.image lift) (r ∘ Sym2.map π) k (lifted B lift) := by
  have pi := project_inj h
  constructor
  · intro p hp
    obtain ⟨⟨a,b⟩,hb,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha,hr⟩ := hd.1 _ hb
    obtain ⟨hb',lt⟩ := Finset.mem_filter.mp hr
    refine ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨b,hb',rfl⟩,?_⟩⟩
    change r (Sym2.map π (lift b)) < r (Sym2.map π (lift a))
    rwa [h a ha,h b hb']
  intro C sub hc a last
  let p := Sym2.map π
  have back : ∀ b ∈ C, p b ∈ E ∧ lift (p b) = b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hb)
    unfold p
    rw [h x hx]
    exact ⟨hx,rfl⟩
  have ss : C.image p ⊆ E := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact (back b hb).1
  obtain ⟨D,hs,cy,ha⟩ := project_cycle π hc last.1
    (fun _ hx _ hy => pi (sub hx) (sub hy)) (fun z hz => simple z (ss hz))
  have le : D.card ≤ C.card := (Finset.card_le_card hs).trans Finset.card_image_le
  have ld : Last D r (p a) := by
    refine ⟨ha,?_⟩
    intro x hx
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (hs hm)
    exact last.2 b (Finset.mem_erase.mpr ⟨fun eq => ne (congrArg p eq),hb⟩)
  obtain ⟨long,short⟩ := hd.2 D (hs.trans ss) cy (p a) ld
  have pair : ∀ x ∈ D, (p a,x) ∈ B → lift x ∈ C ∧ (a,lift x) ∈ lifted B lift := by
    intro x hx hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (hs hx)
    refine ⟨by rwa [(back b hb).2],Finset.mem_image.mpr ⟨(p a,p b),hp,?_⟩⟩
    exact Prod.ext (back a last.1).2 rfl
  constructor
  · intro sz
    obtain ⟨x,hx,hb⟩ := long (le.trans sz)
    exact ⟨lift x,pair x hx hb⟩
  · intro sz
    obtain ⟨x,hx,y,hy,ne,bx,by'⟩ := short (le.trans sz)
    obtain ⟨fx,px⟩ := pair x hx bx
    obtain ⟨fy,py⟩ := pair y hy by'
    exact ⟨_,fx,_,fy,fun eq => ne (lift_inj h (ss (hs hx)) (ss (hs hy)) eq),px,py⟩

end EpicFail.Odd
