import PairTwo.Routes
open Finset
namespace WA.Exec.Pair
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
  {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ} {r : Trail V}

theorem choose_tight {t : Trail V} (h : t ∈ options N F y x (book N F y k))
    (tight : Tight N.real x y (t.cost:ℝ)) :
    ∃ r, (x,r) ∈ book N F y (k+1) ∧ (r.cost:ℝ) = t.cost ∧ r.count ≤ t.count := by
  obtain ⟨r,e,le,c⟩ := best_le h
  have row := book_iff.mpr e
  have q := book_sound row
  have eq := le_antisymm le (tight _ (q.use q.sub))
  exact ⟨r,row,eq,c (Rat.cast_injective eq.symm)⟩

/-- Compare with every geodesic, including those tied at the first cost. -/
theorem dynamic (p : Path N.real F x y a i A Z) (tight : Tight N.real x y a)
    (size : #Z ≤ k) : ∃ r, (x,r) ∈ book N F y k ∧ (r.cost:ℝ) = a ∧ r.count ≤ i := by
  induction p generalizing k with
  | nil z =>
    cases k with
    | zero => simp at size
    | succ k =>
      simpa only [start,Rat.cast_zero] using choose_tight (F := F) (N := N) (x := z) (y := z)
        (k := k) (t := start z) (options_iff.mpr (.inl ⟨rfl,rfl⟩)) (by simpa [start] using tight)
  | @step x z y a i A Z e q ih =>
    have ne : x ∉ Z := by
      intro hx
      obtain ⟨b,c,_,_,_,_,_,_,l,w,eq,_⟩ := q.cut hx
      linarith [tight _ (w.use w.sub),l.nn,N.real.pos _ e]
    have short : Tight N.real z y a := by
      intro c hc
      linarith [tight _ ((Can.edge e e).add hc)]
    have size' : #(insert x Z) ≤ k := by convert size using 2; ext; simp
    rw [card_insert_of_notMem ne] at size'
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨p,h,eq,le⟩ := ih short (show #Z ≤ k by omega)
      have val : ((step N F x z p).cost:ℝ) = N.real.w s(x,z) + a := by
        simp only [step,Rat.cast_add,eq]; rfl
      obtain ⟨u,mem,eu,lu⟩ := choose_tight (N := N) (F := F) (x := x) (y := y)
        (t := step N F x z p) (options_iff.mpr (.inr ⟨z,p,h,e,rfl⟩)) (by rw [val]; exact tight)
      refine ⟨u,mem,eu.trans val,lu.trans ?_⟩
      simp only [step,miss]
      by_cases hf : s(x,z) ∈ F <;> simp [hf,le]

theorem optimal (p : Path N.real F x y (dist N.real x y) i A Z) :
    ∃ r, route N F x y = some r ∧ (r.cost:ℝ) = dist N.real x y ∧ r.count ≤ i := by
  obtain ⟨t,ht,eq,le⟩ := dynamic p (tight_dist _ _ _) (card_le_univ Z)
  have mem : t ∈ (book N F y (Fintype.card V)).filterMap
      (fun p => if p.1 = x then some p.2 else none) :=
    List.mem_filterMap.mpr ⟨(x,t),ht,by simp⟩
  obtain ⟨r,e,l,c⟩ := best_le mem
  have q := route_sound (N := N) (F := F) (x := x) (y := y) e
  have cost := le_antisymm (l.trans eq.le) q.lower
  exact ⟨r,e,cost,(c (Rat.cast_injective (eq.trans cost.symm))).trans le⟩

theorem route_spec (h : route N F x y = some r) :
    (r.cost:ℝ) = dist N.real x y ∧
    Path N.real F x y (dist N.real x y) r.count r.edges r.nodes ∧
    #(r.edges \ F) = r.count ∧ ∀ L, Ready N.real F L (x,y) ↔ r.count ≤ L := by
  have p := route_sound h
  obtain ⟨_,_,_,q⟩ := geodesic F (G := N.real) (x := x) (y := y) ⟨_,p.use p.sub⟩
  obtain ⟨_,e,eq,_⟩ := optimal q
  rw [h] at e
  cases e
  rw [eq] at p
  refine ⟨eq,p,by convert p.exactCost (tight_dist _ _ _) using 2; ext; simp,fun L => ⟨?_,fun hl => ⟨_,hl,_,_,p⟩⟩⟩
  rintro ⟨_,le,_,_,path⟩
  obtain ⟨_,e,_,l⟩ := optimal path
  rw [h] at e
  cases e
  exact l.trans le

theorem absent (h : route N F x y = none) : ¬ Reach N.real x y := by
  intro r
  obtain ⟨_,_,_,p⟩ := geodesic F r
  obtain ⟨_,e,_⟩ := optimal p
  simp [h] at e

end WA.Exec.Pair
