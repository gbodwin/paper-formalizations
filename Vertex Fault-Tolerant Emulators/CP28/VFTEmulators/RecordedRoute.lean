import VFTEmulators.Select
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}

open scoped ENNReal
variable [DecidableEq V] [DecidableEq B]
  {K : Word B → Prop} {G : Graph V} {W : Sym2 V → ℝ≥0∞}
  {H : Sym2 B → Graph V} {f : ℕ}

theorem before (h : Seg D K u (l ++ e :: r)) (top : Top D (l ++ e :: r) e) :
    ∀ a ∈ l ++ r, D.rank a < D.rank e := by
  obtain ⟨_,nd,inside,_⟩ := info D h
  intro a ha
  have m : a ∈ l ++ e :: r := by
    rcases List.mem_append.mp ha with m|m <;> simp [m]
  apply lt_of_le_of_ne (top.2 a m)
  intro eq
  have same := D.inj (inside a m) (inside e top.1) eq
  subst a
  rcases List.mem_append.mp ha with le|ri
  · exact (List.nodup_append.mp nd).2.2 e le e (by simp) rfl
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 ri

theorem nodes (h : Seg D K u p) (ne : p ≠ []) {x y : B} (t : Travel D.G x p y)
    (record : GreedyRecord D.G D.π D.rank D.F f k G W H) :
    (support D.π p).card = p.length+1 := by
  obtain ⟨len,nd,inside,avoid,_⟩ := info D h
  have proj : p.toFinset ⊆ D.G := fun a ha => inside _ (List.mem_toFinset.mp ha)
  have inc := fun a (ha : a ∈ p.toFinset) => in_support D.π (List.mem_toFinset.mp ha)
  have sep := forcing_separates record proj (fun a ha b hb =>
    ⟨disjoint_left.mp (avoid a (List.mem_toFinset.mp ha)) (inc b hb).1,
      disjoint_left.mp (avoid a (List.mem_toFinset.mp ha)) (inc b hb).2⟩)
  have cnt := List.toFinset_card_of_nodup nd
  have someNode : (support D.π p).Nonempty := by
    cases p with
    | nil => contradiction
    | cons a p => exact ⟨_,(in_support D.π (List.mem_cons_self (a := a) (l := p))).1⟩
  have bound := (card_le_card (subset_insert _ _)).trans (t.bound D.π)
  have low := separated_forest (support D.π p) someNode inc sep
    (fun _ a _ b => D.inj (proj a) (proj b)) (by omega)
  omega

variable [Fintype V]

theorem usable (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (h : Seg D K u (l ++ e :: r)) (top : Top D (l ++ e :: r) e)
    {uv : V × V} (ep : endsAt D.G D.π (l ++ e :: r) uv)
    {J : Graph V} (inc : J ⊆ H e)
    (kept : ∀ a ∈ l ++ r, projectEdge D.π a ∈ J) :
    uv ∈ useful G J (undirected W) (2*k-1) (D.F e) (leftEnd D.π e) (rightEnd D.π e) := by
  obtain ⟨x,y,path,rfl⟩ := ep
  obtain ⟨u,v,tl,ee,_,tr⟩ := path.splitAt
  obtain ⟨len,_,inside,avoid,_⟩ := info D h
  have em : e ∈ l ++ e :: r := by simp
  have ge := inside e em
  have safe := disjoint_left.mp (avoid e em)
  have ends : D.π x ∈ support D.π (l ++ e :: r) ∧ D.π y ∈ support D.π (l ++ e :: r) := by
    cases l with
    | nil => exact path.endpoints D.π
    | cons => exact path.endpoints D.π
  let c := W s(leftEnd D.π e,rightEnd D.π e)
  have step : ∀ a ∈ l ++ r, leftEnd D.π a ∉ D.F e ∧ rightEnd D.π a ∉ D.F e ∧
      cost G (J) (undirected W) (D.F e) (leftEnd D.π a) (rightEnd D.π a) ≤ c := by
    intro a ha
    have m : a ∈ l ++ e :: r := by rcases List.mem_append.mp ha with i|i <;> simp [i]
    have atA := inside a m
    have i := safe (in_support D.π m).1
    have j := safe (in_support D.π m).2
    obtain ⟨old,le⟩ := record.earlier e ge a atA (before D h top a ha)
    exact ⟨i,j,(edge _ i j ⟨old.1,kept a ha⟩).trans ((edge _ i j (record.input_edge _ atA)).trans le)⟩
  have surv : D.π v ∉ D.F e := safe (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr em,
    by rw [ee,parents_pair]; simp⟩)
  have left := tl.price (safe ends.1) (fun a ha => step _ (List.mem_append.mpr (.inl ha)))
  have right := tr.price surv (fun a ha => step _ (List.mem_append.mpr (.inr ha)))
  obtain ⟨_,ha,hb,farH⟩ := record.witness e ge
  have far := farH.trans_le (antitone inc (dist G (undirected W) (D.F e)) (D.F e) _ _)
  have short : dist G (undirected W) (D.F e) (leftEnd D.π e) (rightEnd D.π e) ≤ c :=
    edge _ ha hb (record.input_edge e ge)
  have ok : 2*(l.length+r.length)+1 ≤ 2*k-1 := by
    rw [List.length_append,List.length_cons] at len
    omega
  have orient := Sym2.eq_iff.mp ((orient_eq e).trans ee)
  rcases orient with eq|eq
  · have a : leftEnd D.π e = D.π u := congrArg D.π eq.1
    have b : rightEnd D.π e = D.π v := congrArg D.π eq.2
    rw [← a] at left
    rw [← b] at right
    exact one_shortcut (safe ends.1) (safe ends.2) short far left right rfl ok
  have a : leftEnd D.π e = D.π v := congrArg D.π eq.1
  have b : rightEnd D.π e = D.π u := congrArg D.π eq.2
  rw [← b] at left
  rw [← a] at right
  rw [useful_reverse]
  rw [reverse_cost (w := undirected W) (F := D.F e) (fun _ _ => congrArg W Sym2.eq_swap) G] at short
  change (↑(2*k-1 : ℕ) : ℝ≥0∞)*c < cost G J (undirected W) (D.F e) (leftEnd D.π e) (rightEnd D.π e) at far
  rw [cost_swap] at far
  exact one_shortcut (safe ends.1) (safe ends.2) short far left right (congrArg W Sym2.eq_swap) ok

end
end VFTEmulators.Inter
