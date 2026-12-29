import VFTEmulators.Pieces

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V B : Type*} {G H : Graph V} {J : Graph B}
    {W : Sym2 V → ℝ≥0∞} {k f t m n : ℕ} {π : B → V}
    {ρ : Sym2 B → ℕ} {F : Sym2 B → Finset V} {U : Finset V}
    {preH : Sym2 B → Graph V} {p l r : List (Sym2 B)} {e : Sym2 B}
    {x y : B} {c : ℝ≥0∞}

theorem cost_swap (G H : Graph V) (W : Sym2 V → ℝ≥0∞) (U : Finset V) (x y : V) :
    cost G H (undirected W) U x y = cost G H (undirected W) U y x :=
  reverse_cost (reverse_cost (fun _ _ => congrArg W Sym2.eq_swap) G) H _ _

theorem Travel.price (path : Travel J x p y) (start : π x ∉ U)
    (step : ∀ a ∈ p, leftEnd π a ∉ U ∧ rightEnd π a ∉ U ∧
      cost G H (undirected W) U (leftEnd π a) (rightEnd π a) ≤ c) :
    cost G H (undirected W) U (π x) (π y) ≤ (p.length : ℝ≥0∞)*c := by
  induction path with
  | nil => simp [cost,self _ _ start]
  | @cons x z y q _ _ ih =>
    obtain ⟨left,right,le⟩ := step _ (List.mem_cons_self ..)
    have a : π z ∉ U ∧ cost G H (undirected W) U (π x) (π z) ≤ c := by
      unfold leftEnd rightEnd at *
      rcases Sym2.eq_iff.mp (orient_eq s(x,z)) with h|h
      · rw [h.1,h.2] at le
        rw [h.2] at right
        exact ⟨right,le⟩
      rw [h.1,h.2,cost_swap] at le
      rw [h.1] at left
      exact ⟨left,le⟩
    have tail := ih a.1 (fun u m => step _ (List.mem_cons_of_mem _ m))
    refine (tri H _ U (π x) (π z) (π y)).trans ((add_le_add a.2 tail).trans_eq ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

variable [Fintype V] [DecidableEq V]

theorem one_shortcut {x y a b : V}
    (hx : x ∉ U) (hy : y ∉ U) (close : dist G (undirected W) U a b ≤ c)
    (far : (t : ℝ≥0∞)*c < cost G H (undirected W) U a b)
    (left : cost G H (undirected W) U x a ≤ (m : ℝ≥0∞)*c)
    (right : cost G H (undirected W) U b y ≤ (n : ℝ≥0∞)*c)
    (eq : W s(a,b) = c) (hlen : 2*(m+n)+1 ≤ t) :
    (x,y) ∈ useful G H (undirected W) t U a b := by
  let w := undirected W
  let D := dist G w U
  have back : cost G H w U a x ≤ (m : ℝ≥0∞)*c := (cost_swap ..).le.trans left
  have ret : cost G H w U y b ≤ (n : ℝ≥0∞)*c := (cost_swap ..).le.trans right
  have ne : x ≠ y := by
    intro same
    rw [same] at back
    apply not_le_of_gt far
    refine (tri H D U a y b).trans ((add_le_add back ret).trans ?_)
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul' (by exact_mod_cast (show m+n ≤ t by omega)) le_rfl
  have bridge : D x y ≤ (m : ℝ≥0∞)*c + (c + (n : ℝ≥0∞)*c) :=
    (tri G w U x a y).trans (add_le_add ((no_contraction ..).trans left)
      ((tri G w U a b y).trans (add_le_add close ((no_contraction ..).trans right))))
  let A := insert s(x,y) H
  have sub : H ⊆ A := subset_insert ..
  have mid : dist A D U x y ≤ _ := (edge D hx hy (show Adj A x y from ⟨ne,mem_insert_self ..⟩)).trans bridge
  apply useful_iff.mpr
  refine ⟨ne,?_⟩
  change dist A D U a b ≤ (t : ℝ≥0∞)*W s(a,b)
  rw [eq]
  refine (tri A D U a x b).trans ((add_le_add ((antitone sub D U a x).trans back)
    ((tri A D U x y b).trans (add_le_add mid ((antitone sub D U y b).trans ret)))).trans ?_)
  calc
    _ = ((2*(m+n)+1 : ℕ) : ℝ≥0∞)*c := by push_cast; ring
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hlen) le_rfl

variable [DecidableEq B]

theorem candidate_useful (record : GreedyRecord J π ρ F f k G W preH)
    (hw : Set.InjOn ρ ↑J) (h : Candidate J π ρ F k (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e)
    {uv : V × V} (ep : endsAt J π (l ++ e :: r) uv) :
    uv ∈ useful G (preH e) (undirected W) (2*k-1) (F e) (leftEnd π e) (rightEnd π e) := by
  obtain ⟨x,y,path,rfl⟩ := ep
  obtain ⟨u,v,tl,ee,_,tr⟩ := path.splitAt
  obtain ⟨len,_,_,_,inside,avoid⟩ := h.info
  have em : e ∈ l ++ e :: r := by simp
  have ge := inside e em
  have safe := disjoint_left.mp (avoid e em)
  have ends : π x ∈ support π (l ++ e :: r) ∧ π y ∈ support π (l ++ e :: r) := by
    cases l with
    | nil => exact path.endpoints π
    | cons => exact path.endpoints π
  let c := W s(leftEnd π e,rightEnd π e)
  have step : ∀ a ∈ l ++ r, leftEnd π a ∉ F e ∧ rightEnd π a ∉ F e ∧
      cost G (preH e) (undirected W) (F e) (leftEnd π a) (rightEnd π a) ≤ c := by
    intro a ha
    have m : a ∈ l ++ e :: r := by rcases List.mem_append.mp ha with i|i <;> simp [i]
    have atA := inside a m
    have i := safe (in_support π m).1
    have j := safe (in_support π m).2
    obtain ⟨kept,le⟩ := record.earlier e ge a atA (h.before top hw a ha)
    exact ⟨i,j,(edge _ i j kept).trans ((edge _ i j (record.input_edge _ atA)).trans le)⟩
  have surv : π v ∉ F e := safe (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr em,
    by rw [ee,parents_pair]; simp⟩)
  have left := tl.price (safe ends.1) (fun a ha => step _ (List.mem_append.mpr (.inl ha)))
  have right := tr.price surv (fun a ha => step _ (List.mem_append.mpr (.inr ha)))
  obtain ⟨_,ha,hb,far⟩ := record.witness e ge
  have short : dist G (undirected W) (F e) (leftEnd π e) (rightEnd π e) ≤ c :=
    edge _ ha hb (record.input_edge e ge)
  have ok : 2*(l.length+r.length)+1 ≤ 2*k-1 := by
    rw [List.length_append,List.length_cons] at len
    omega
  have orient := Sym2.eq_iff.mp ((orient_eq e).trans ee)
  rcases orient with eq|eq
  · have a : leftEnd π e = π u := congrArg π eq.1
    have b : rightEnd π e = π v := congrArg π eq.2
    rw [← a] at left
    rw [← b] at right
    exact one_shortcut (safe ends.1) (safe ends.2) short far left right rfl ok
  have a : leftEnd π e = π v := congrArg π eq.1
  have b : rightEnd π e = π u := congrArg π eq.2
  rw [← b] at left
  rw [← a] at right
  rw [useful_reverse]
  rw [reverse_cost (w := undirected W) (F := F e) (fun _ _ => congrArg W Sym2.eq_swap) G] at short
  change (↑(2*k-1 : ℕ) : ℝ≥0∞)*c < _ at far
  rw [cost_swap] at far
  exact one_shortcut (safe ends.1) (safe ends.2) short far left right (congrArg W Sym2.eq_swap) ok

end
end VFTEmulators
