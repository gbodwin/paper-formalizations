import Masks
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s t : Rows P V} {ps : List P} {vs : List V}
  {n p m k : Nat} {r : P} {v : Nat → V} {e : Nat → P}

theorem Data.subsetRows (data : Data E s ps vs) (ts : t.Sublist s) :
    Data (restrict E (inc t)) t ps vs := by
  have sys := data.sys.restrictTo (inc t)
  have eq : (fun q x => inc s q x ∧ inc t q x) = inc t := by
    funext q x
    exact propext ⟨And.right,fun h => ⟨ts.subset h,h⟩⟩
  rw [eq] at sys
  exact ⟨sys,ts.nodup data.nd,data.labels,data.vertices,
    fun x h => data.row x (ts.subset h),fun x h => data.col x (ts.subset h)⟩

theorem twoAt {x : V} {a b : P} (ha : inc s a x) (hb : inc s b x) (ne : a ≠ b) :
    2 ≤ mass s Prod.snd x := by
  have nd : [(a,x),(b,x)].Nodup := by simp [ne]
  apply nd.length_le_of_subset
  intro z hz
  simp at hz
  rcases hz with h|h <;> subst z
  · exact sel.mpr ⟨ha,rfl⟩
  exact sel.mpr ⟨hb,rfl⟩

theorem walkMass (sys : System E (inc s)) (w : Walk E All r m v e)
    (simple : ∀ i j, i < j → j ≤ m → v i ≠ v j)
    (adj : ∀ i, i+1 < m → e i ≠ e (i+1)) : 2*(m+1) ≤ s.length := by
  let l := (List.range (m+1)).map v
  have nd : l.Nodup := by
    apply mapDistinct List.nodup_range
    intro i hi j hj h
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact False.elim (simple i j lt (by omega) h)
    · exact eq
    exact False.elim (simple j i gt (by omega) h.symm)
  have le : l.length*2 ≤ s.length := by
    apply minimum s Prod.snd l 2 nd
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have top := List.mem_range.mp hi
    have pos := w.pos
    by_cases zero : i = 0
    · subst i
      exact twoAt (sys.support (w.step 0 pos)).1 (sys.support w.river).1 (w.diff 0 pos)
    have a := (sys.support (w.step (i-1) (by omega))).2
    rw [show i-1+1=i by omega] at a
    by_cases last : i=m
    · subst i; exact twoAt a (sys.support w.river).2 (w.diff _ (by omega))
    have diff := adj (i-1) (by omega)
    rw [show i-1+1=i by omega] at diff
    exact twoAt a (sys.support (w.step i (by omega))).1 diff
  simpa [l,Nat.mul_comm] using le

def unbridged (E : Edge P V) (p : Nat) (t : Rows P V) :=
  Free (restrict E (inc t)) All p

def clearCuts (E : Edge P V) (g : Nat) (t : Rows P V) :=
  NoBypass (restrict E (inc t)) g

theorem unbridgedEmpty (E : Edge P V) (p : Nat) : unbridged E p [] := by
  intro _ _ _ _ _ w
  exact List.not_mem_nil w.river.2.1

theorem clearEmpty (E : Edge P V) (k : Nat) : clearCuts E k [] := by
  rintro _ _ ⟨_,_,_,w⟩
  exact List.not_mem_nil w.river.2.1

theorem Data.largeBridge (data : Data E s ps vs) (free : Free E All k)
    (ts : t.Sublist s) (bad : ¬ unbridged E p t) :
    2*(k+1) ≤ t.length := by
  apply Nat.le_of_not_lt
  intro small
  apply bad
  intro r m v e _ w
  have le := walkMass (data.subsetRows ts).sys w.toWalk w.nodes
    (fun i hi => w.paths i (i+1) (by omega) hi)
  exact (free.restrictTo (inc t)) (by omega : m+1 ≤ k) w

/-- A shortest detour also uses at least two incidences at each point,
even when a nonadjacent label repeats. -/
theorem Data.largeBypass (data : Data E s ps vs) (ts : t.Sublist s)
    (bad : ¬ clearCuts E k t) :
    ∃ l, l < k ∧ HasWalk (restrict E (inc t)) All l ∧ 2*(l+1) ≤ t.length := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro m small h
  obtain ⟨l,le,⟨r,v,e,w⟩,min⟩ := h.shortest
  have d := data.subsetRows ts
  refine no ⟨l,by omega,⟨_,_,_,w⟩,walkMass d.sys w (w.simple d.sys.orders min) ?_⟩
  intro i hi eq
  have gap : Gap (restrict E (inc t)) 1 := fun _ _ _ _ hd _ _ => by omega
  have := (w.repeatBound d.sys.orders min gap (by omega : i < i+1) hi eq).2
  omega

end Bridge.Clean
