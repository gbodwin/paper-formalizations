import PathDiscrepancy.Shortcuts
/-! Appendix B. Retained endpoints give the new all-pairs table.
Rows whose original endpoints were deleted are trimmed to their first
and last retained vertices. An empty row cannot witness a positive bound. -/
namespace PathDiscrepancy.Shortcuts
open Ordered Finset
variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {T : V → V → List V} {Y : Finset V}

theorem System.survives (h : System a w T) (x y : V) (hx : x ∈ Y) (hy : y ∈ Y) :
    uniqueSimple (arc T Y) (price w T) x y (retain Y (T x y)) := by
  have old := h.shortest x y
  obtain ⟨r,c⟩ := h.suppress hx hy (geodesic h.pos old) ⟨old.1.1,old.1.2.1⟩
  exact ((h.expansion Y).transfer h.pos hx old r (old.2.1.filter _) c.symm).1

theorem System.trim (h : System a w T) (Y : Finset V) (x y : V) :
    retain Y (T x y) = [] ∨ ∃ s t : Y, retain Y (T x y) = retain Y (T s t) := by
  rcases frame (T x y) Y with nil|⟨l,c,r,s,t,eq,hs,ht,e,left,right⟩
  · exact .inl nil
  have g := (geodesic h.pos (h.shortest x y)).infix (show c <:+: T x y from ⟨l,r,eq.symm⟩)
  right
  refine ⟨⟨s,hs⟩,⟨t,ht⟩,?_⟩
  change retain Y (T x y) = retain Y (T s t)
  rw [h.identify g e,eq]
  unfold retain at left right ⊢
  rw [List.filter_append,List.filter_append,left,right]
  simp

theorem System.deleted (h : System a w T) (Y : Finset V) :
    ∃ Q : Y → Y → List Y, System (fun x y : Y => arc T Y x y)
      (fun x y : Y => price w T x y) Q ∧
      ∀ x y, (Q x y).map Subtype.val = retain Y (T x y) := by
  have ex : ∀ x y : Y, ∃ p : List Y, p.map Subtype.val = retain Y (T x y) :=
    fun x y => Domain.represent _ (by rw [retain_toFinset]; exact inter_subset_left)
  choose Q eq using ex
  refine ⟨Q,⟨fun _ _ k => h.symmetric _ _ k,fun _ _ => h.prices _ _,
    fun _ _ k => h.positive _ _ k,?_⟩,eq⟩
  intro x y
  obtain ⟨s,t,g⟩ := Domain.included (b := fun u v : Y => arc T Y u v)
    (fun _ _ => Iff.rfl) (h.survives x y x.property y.property) (eq x y)
  have m := (h.survives x y x.property y.property).1
  rw [← eq x y] at m
  have a1 : s = x := by
    apply Subtype.ext
    have head := m.1
    rw [List.head?_map,g.1.1] at head
    exact Option.some.inj head
  have a2 : t = y := by
    apply Subtype.ext
    have last := m.2.1
    rw [List.getLast?_map,g.1.2.1] at last
    exact Option.some.inj last
  rwa [a1,a2] at g

theorem retained_answer (p : List V) (q : List Y) (eq : q.map Subtype.val = retain Y p)
    (c : Y → Bool) (d : V → Bool) (agree : ∀ x : Y, d x = c x) :
    linearAnswer Y p.toFinset d = linearAnswer univ q.toFinset c := by
  have set : Y ∩ p.toFinset = q.toFinset.image Subtype.val := by
    rw [← retain_toFinset,← eq]
    ext x
    simp only [List.mem_toFinset,List.mem_map,mem_image]
  rw [linearAnswer_eq,linearAnswer_eq,univ_inter,set,sum_image Subtype.val_injective.injOn]
  exact sum_congr rfl (fun x _ => congrArg sign (agree x))

def Ordinary (R : Type*) [Field R] [LinearOrder R] (V : Type*) [Fintype V] [DecidableEq V]
    (n B : ℕ) :=
  ∃ (b : V → V → Prop) (d : V → V → R) (Q : V → V → List V),
    System b d Q ∧ (∀ u, ¬b u u) ∧
    ∀ c : V → Bool, ∃ x y, n ≤ B * (linearAnswer univ (Q x y).toFinset c).natAbs^4

theorem ordinary [Fintype V] (h : System a w T) {n B : ℕ} (pos : 0 < n)
    (lower : lowerWitness (univ : Finset (V × V)) univ (fun e => (T e.1 e.2).toFinset) n B) :
    ∃ Y : Finset V, Ordinary R Y n B := by
  obtain ⟨Y,_,bad⟩ := lower
  obtain ⟨Q,g,eq⟩ := h.deleted Y
  refine ⟨Y,_,_,Q,g,?_,?_⟩
  · intro u e
    have nd := (h.shortest u u).2.1.filter (fun x => decide (x ∈ Y))
    change (retain Y (T u u)).Nodup at nd
    rw [e.2.2] at nd
    simp at nd
  intro c
  let d : V → Bool := fun x => if hx : x ∈ Y then c ⟨x,hx⟩ else false
  obtain ⟨⟨x,y⟩,_,lb⟩ := bad d
  change n ≤ B * (linearAnswer Y (T x y).toFinset d).natAbs^4 at lb
  rcases h.trim Y x y with empty|⟨s,t,keep⟩
  · rw [linearAnswer_eq,← retain_toFinset,empty] at lb
    simp at lb
    omega
  exact ⟨s,t,by rwa [← retained_answer _ _ ((eq s t).trans keep.symm) c d
    (fun u => by simp [d,u.property])]⟩

end PathDiscrepancy.Shortcuts
