import Windows
set_option autoImplicit false
namespace Bridge.Clean
variable {P V X : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {r : P} {v : Nat → V} {e : Nat → P} {m k : Nat} {l : List X} {f : V → X}

/-- Reachability with all precedences of one label omitted, including length zero. -/
def via (E : Edge P V) (r : P) (x y : V) :=
  ∃ d, Route (fun a b => ∃ q, q ≠ r ∧ E q a b) x y d

def separate (E : Edge P V) (f : V → X) :=
  ∀ r x y, via E r x y → f x = f y → x = y

/-- One set per ordered pair of vertices, common to all alternative routes. -/
noncomputable def channel (E : Edge P V) (l : List X) (f : V → X) (x y : V) :=
  select l (fun c => ∃ r z, E r x y ∧ via E r x z ∧ via E r z y ∧ f z = c)

theorem segmentVia (w : Witness E All r m v e) (i j : Nat) (a : i ≤ j) (b : j ≤ m) :
    via E r (v i) (v j) := by
  refine ⟨j-i,fun t => v (i+t),rfl,?_,?_⟩
  · simp only [Nat.add_sub_of_le a]
  intro t ht
  exact ⟨e (i+t),w.diff _ (by omega),w.step _ (by omega)⟩

theorem crowded {t : List X} {K : P → V → Prop}
    (sep : separate E f) (w : Witness (restrict E K) All r m v e)
    (present : ∀ q x, K q x → f x ∈ t) (tl : t.Sublist l) :
    m+1 ≤ count (channel E l f (v 0) (v m)) (· ∈ t) := by
  have z := projectWitness w
  rw [← @List.length_range (m+1)]
  apply cardMap (f := fun i => f (v i)) List.nodup_range
  · intro i hi
    have h := List.mem_range.mp hi
    have kept : f (v i) ∈ t := by
      by_cases a : i = m
      · rw [a]; exact present r _ w.river.2.2
      exact present _ _ (w.step i (by omega)).2.1
    exact sel.mpr ⟨sel.mpr ⟨tl.subset kept,r,v i,z.river,segmentVia z 0 i (by omega) (by omega),
      segmentVia z i m (by omega) (by omega),rfl⟩,kept⟩
  intro i hi j hj eq
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (w.nodes i j a (by omega) (sep r _ _ (segmentVia z i j (by omega) (by omega)) eq))
  · exact a
  exact False.elim (w.nodes j i a (by omega) (sep r _ _ (segmentVia z j i (by omega) (by omega)) eq.symm))

noncomputable def channels (E : Edge P V) (l : List X) (f : V → X) (vs : List V) (L : Nat) :=
  select ((square vs).map (fun z => channel E l f z.1 z.2)) (fun b => b.length ≤ L)

variable {n p I C : Nat}

theorem channelBound (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (best : InfiniteMax false n p I)
    (hk : 1 ≤ k) (log : n ≤ 2^k) (nd : l.Nodup) (fits : ∀ x ∈ vs, f x ∈ l)
    (sep : separate E f) (K : P → V → Prop)
    (thin : ∀ r x y, restrict E K r x y → (channel E l f x y).length ≤ C*k) :
    (retained s K).length ≤ 2*2^(C+3)*I := by
  let windows := channels E l f vs (C*k)
  let pool := tests k windows
  have num : windows.length ≤ n*n := by
    apply Nat.le_trans sub.length_le
    rw [List.length_map,sqLength,nv]; exact Nat.le_refl _
  have inside : ∀ b ∈ windows, b.Sublist l := by
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (sel.mp hb).1
    exact sub
  have h := winPrice (C := C) hk log num (fun _ b => (sel.mp b).2)
  let c := 2^(C+3)-1
  have ce : c+1 = 2^(C+3) := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  rw [← ce] at h ⊢
  apply weightedBound nd (fun z : P × V => f z.2)
    (fun z a => fits _ ((data.filtered K).col z a)) pool c (k+1) I (testsLarge nd inside) h
  intro t tl clear
  let J := fun (_ : P) (x : V) => f x ∈ t
  have no : Free (restrict (restrict E K) J) All p := by
    intro r m v e _ z
    have w : Witness (restrict E (fun q x => K q x ∧ J q x)) All r m v e :=
      ⟨⟨z.pos,⟨z.river.1.1,⟨z.river.1.2.1,z.river.2.1⟩,z.river.1.2.2,z.river.2.2⟩,by
        intro i hi
        have a := z.step i hi
        exact ⟨a.1.1,⟨a.1.2.1,a.2.1⟩,a.1.2.2,a.2.2⟩,z.prior,z.diff⟩,z.nodes,z.paths⟩
    have mem : channel E l f (v 0) (v m) ∈ windows := by
      obtain ⟨a,b⟩ := data.sys.support z.river.1.1
      exact sel.mpr ⟨List.mem_map.mpr ⟨(v 0,v m),
        inSquare.mpr ⟨data.col (r,_) a,data.col (r,_) b⟩,rfl⟩,thin r _ _ z.river.1⟩
    have low := crowded sep w (fun _ _ a => a.2) tl
    have high := avoidTests clear _ mem
    exact free (by omega : m+1 ≤ k) (projectWitness w)
  exact best.2 _ ⟨_,_,_,All,_,_,_,rfl,(data.filtered K).filtered J,no,np,nv,rfl⟩
end Bridge.Clean
