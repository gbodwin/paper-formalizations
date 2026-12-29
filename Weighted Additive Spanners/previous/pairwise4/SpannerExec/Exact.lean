import SpannerExec.Routes
open Finset
namespace WA.Exec
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}
variable {r : Route V}

theorem put {c : Route V} (h : c ∈ choices N F y x (rows N F y k)) :
    ∃ r, (x,r) ∈ rows N F y (k+1) ∧ (r.cost:ℝ) ≤ c.cost := by
  obtain ⟨r,e,le⟩ := least_le Route.cost h
  exact ⟨r,row_iff.mpr e,Rat.cast_le.mpr le⟩

/-- Positive weights exclude revisits on a shortest retained walk. A table of k
rounds therefore covers any optimum visiting at most k distinct vertices. -/
theorem dynamic (p : Path N.real F x y a i A Z) (zero : i = 0)
    (short : ∀ b, Can N.real F x y b → a ≤ b) (hc : #Z ≤ k) :
    ∃ r, (x,r) ∈ rows N F y k ∧ (r.cost:ℝ) ≤ a := by
  induction p generalizing k with
  | nil z =>
    cases k with
    | zero => simp at hc
    | succ k =>
      obtain ⟨r,h,le⟩ := put (N := N) (F := F) (k := k) (x := z) (y := z)
        (c := emptyRoute V) (choice_iff.mpr (.inl ⟨rfl,rfl⟩))
      exact ⟨r,h,by simpa [emptyRoute] using le⟩
  | @step x z y a i A Z e q ih =>
    have he : s(x,z) ∈ F := by
      by_contra hn
      simp [miss,hn] at zero
    simp [miss,he] at zero
    have ne : x ∉ Z := by
      intro hx
      obtain ⟨b,c,j,l,_,_,_,_,left,right,eq,hj,_⟩ := q.cut hx
      have hl : l = 0 := by omega
      subst l
      linarith [left.nn,short c right.zero,N.real.pos _ e]
    have short' : ∀ b, Can N.real F z y b → a ≤ b := by
      intro b hb
      linarith [short _ ((Can.edge e he).add hb)]
    have hc' : #(insert x Z) ≤ k := by convert hc using 2; ext; simp
    rw [card_insert_of_notMem ne] at hc'
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨p,h,le⟩ := ih zero short' (show #Z ≤ k by omega)
      obtain ⟨r,mem,lt⟩ := put (N := N) (F := F) (k := k) (x := x) (y := y)
        (c := extend N x z p) (choice_iff.mpr (.inr ⟨z,p,h,he,rfl⟩))
      refine ⟨r,mem,lt.trans ?_⟩
      simp only [extend,Rat.cast_add]
      exact add_le_add le_rfl le

theorem complete (p : Can N.real F x y a) :
    ∃ r, shortest N F x y = some r ∧ (r.cost:ℝ) ≤ a := by
  obtain ⟨b,⟨d,le,A,Z,q⟩,best⟩ := distance_exists ⟨_,p⟩
  obtain ⟨r,mem,h⟩ := dynamic q rfl (fun c hc => le.trans (best c hc)) (card_le_univ Z)
  obtain ⟨t,ht,lt⟩ := look_le mem
  exact ⟨t,ht,(Rat.cast_le.mpr lt).trans (h.trans (le.trans (best _ p)))⟩

theorem exactDistance (sub : F ⊆ N.E) (h : shortest N F x y = some r) :
    (∃ Z, Path N.real F x y (r.cost:ℝ) 0 r.edges Z) ∧
      ∀ c : ℝ, Can N.real F x y c ↔ (r.cost:ℝ) ≤ c := by
  obtain ⟨Z,q⟩ := sound sub h
  refine ⟨⟨_,q⟩,fun c => ⟨?_,fun le => q.zero.weaken le⟩⟩
  intro hc
  obtain ⟨p,e,le⟩ := complete hc
  rw [h] at e
  exact (Option.some.inj e).symm ▸ le

theorem unreachable (sub : F ⊆ N.E) :
    shortest N F x y = none ↔ ¬∃ c, Can N.real F x y c := by
  constructor
  · rintro h ⟨_,q⟩
    obtain ⟨_,he,_⟩ := complete q
    simp [h] at he
  intro hn
  cases e : shortest N F x y with
  | none => rfl
  | some p =>
    obtain ⟨_,path⟩ := sound sub e
    exact (hn ⟨_,path.zero⟩).elim

theorem original (h : shortest N N.E x y = some r) :
    (r.cost:ℝ) = dist N.real x y ∧ ∀ F, ∃ i Z, Path N.real F x y
      (dist N.real x y) i r.edges Z := by
  obtain ⟨⟨_,p⟩,best⟩ := exactDistance (Subset.refl _) h
  have eq : (r.cost:ℝ) = dist N.real x y :=
    le_antisymm ((best _).mp (exactRoute ⟨_,p.zero⟩)) p.lower
  refine ⟨eq,fun F => ?_⟩
  obtain ⟨i,q⟩ := p.change F
  rw [← eq]
  exact ⟨_,_,q⟩


end WA.Exec
