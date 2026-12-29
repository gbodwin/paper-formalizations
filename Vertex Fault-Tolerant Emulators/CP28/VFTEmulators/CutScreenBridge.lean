import VFTEmulators.CutOnlineBuckets
namespace VFTEmulators.Inter
open Finset Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k)
local notation "S" => cut_span X f b hd t
variable {X f b hd t}
variable {D : View B (cut_span X f b hd t) k} {C : Length.Code V}
  {p l r : Word B} {u : ℕ} {a e : Sym2 B} {uv : V × V} {K : Word B → Prop}


theorem cut_usable {S0 : Graph V} (D : View B S0 k) {G H : Graph V} {f : ℕ}
    (force : forces G H (undirected (fun _ => 1)) f (2*k-1) (leftEnd D.π e) (rightEnd D.π e) (D.F e))
    (adj : Adj G (leftEnd D.π e) (rightEnd D.π e))
    (h : Seg D K u (l ++ e :: r))
    {uv : V × V} (ep : endsAt D.G D.π (l ++ e :: r) uv)
    {J : Graph V} (inc : J ⊆ H) (cheap : J ⊆ G)
    (simple : ∀ x y, s(x,y) ∈ G → x ≠ y)
    (kept : ∀ a ∈ l ++ r, projectEdge D.π a ∈ J) :
    uv ∈ useful G J (undirected (fun _ => 1)) (2*k-1) (D.F e) (leftEnd D.π e) (rightEnd D.π e) := by
  obtain ⟨x,y,path,rfl⟩ := ep
  obtain ⟨u,v,tl,ee,_,tr⟩ := path.splitAt
  obtain ⟨len,_,inside,avoid,_⟩ := info D h
  have em : e ∈ l ++ e :: r := by simp
  have safe := disjoint_left.mp (avoid e em)
  have ends : D.π x ∈ support D.π (l ++ e :: r) ∧ D.π y ∈ support D.π (l ++ e :: r) := by
    cases l with
    | nil => exact path.endpoints D.π
    | cons => exact path.endpoints D.π
  let c : ℝ≥0∞ := 1
  have step : ∀ a ∈ l ++ r, leftEnd D.π a ∉ D.F e ∧ rightEnd D.π a ∉ D.F e ∧
      cost G (J) (undirected (fun _ => 1)) (D.F e) (leftEnd D.π a) (rightEnd D.π a) ≤ c := by
    intro a ha
    have m : a ∈ l ++ e :: r := by rcases List.mem_append.mp ha with i|i <;> simp [i]
    have i := safe (in_support D.π m).1
    have j := safe (in_support D.π m).2
    have g : Adj G (leftEnd D.π a) (rightEnd D.π a) :=
      ⟨simple _ _ (cheap (kept a ha)),cheap (kept a ha)⟩
    exact ⟨i,j,(edge _ i j ⟨g.1,kept a ha⟩).trans (edge (undirected (fun _ => 1)) i j g)⟩
  have surv : D.π v ∉ D.F e := safe (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr em,
    by rw [ee,parents_pair]; simp⟩)
  have left := tl.price (safe ends.1) (fun a ha => step _ (List.mem_append.mpr (.inl ha)))
  have right := tr.price surv (fun a ha => step _ (List.mem_append.mpr (.inr ha)))
  obtain ⟨_,ha,hb,farH⟩ := force
  have far := farH.trans_le (antitone inc (dist G (undirected (fun _ => 1)) (D.F e)) (D.F e) _ _)
  have short : dist G (undirected (fun _ => 1)) (D.F e) (leftEnd D.π e) (rightEnd D.π e) ≤ c :=
    edge _ ha hb adj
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
  rw [reverse_cost (w := (undirected (fun _ => 1))) (F := D.F e) (fun _ _ => rfl) G] at short
  change (↑(2*k-1 : ℕ) : ℝ≥0∞)*c < cost G J (undirected (fun _ => 1)) (D.F e) (leftEnd D.π e) (rightEnd D.π e) at far
  rw [cost_swap] at far
  exact one_shortcut (safe ends.1) (safe ends.2) short far left right (rfl) ok


theorem cut_sees (real : cut_Realizes X f b hd t D) (inc : C.1 ⊆ S)
    (cap : Captured D C a uv) :
    cut_screen X k C (projectEdge D.π a) uv.1 uv.2 ∧ uv.1 ≠ uv.2 := by
  obtain ⟨v,w,h,_,ep,held,e,top,lt,marked⟩ := cap
  have m := (info D h).2.2.1 e top.1
  have he := Length.cut_input X f b hd t (D.inc e m)
  let J := Length.prior X C (projectEdge D.π e)
  have cut_sub : J ⊆ (cut_pre X f b hd t (projectEdge D.π e)).2 := by
    intro x hx
    obtain ⟨mem,old⟩ := mem_filter.mp hx
    exact (Length.cut_sub X f b hd t _).2 (((cut_viewAt X f b hd t he).1 x).mpr ⟨inc mem,old⟩)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem top.1
  have route : ∀ x ∈ l ++ r, projectEdge D.π x ∈ J := by
    intro x hx
    have small := Inter.before D h top x hx
    rw [real.rank,real.rank] at small
    have inside : x ∈ l ++ e::r := by rcases List.mem_append.mp hx with z|z <;> simp [z]
    exact mem_filter.mpr ⟨held x inside,small⟩
  let A := light X (projectEdge D.π e)
  have adj : Adj A (leftEnd D.π e) (rightEnd D.π e) :=
    ⟨X.simple _ _ he,mem_filter.mpr ⟨he,le_rfl⟩⟩
  have cheap : J ⊆ A := by
    intro x hx
    obtain ⟨mem,old⟩ := mem_filter.mp hx
    exact cut_old X f b hd t he (((cut_viewAt X f b hd t he).1 x).mpr ⟨inc mem,old⟩)
  have force : forces A (cut_pre X f b hd t (projectEdge D.π e)).2 unitW f (2*k-1)
      (leftEnd D.π e) (rightEnd D.π e) (D.F e) := by
    rw [real.fault]
    have z := (cut_witness X f b hd t (D.inc e m)).2
    rcases Sym2.eq_iff.mp (orient_eq (projectEdge D.π e)) with q|q
    · rw [q.1,q.2] at z;exact z
    rw [q.1,q.2] at z
    obtain ⟨sz,u,v,far⟩ := z
    refine ⟨sz,v,u,?_⟩
    change _ < cost A _ (undirected (fun _ => 1)) _ _ _
    rw [cost_swap]
    exact far
  have ok := cut_usable D force adj h ep cut_sub cheap
    (fun x y g => X.simple x y (mem_filter.mp g).1) route
  rw [real.rank,real.rank] at lt
  refine ⟨⟨projectEdge D.π e,D.F e,marked,lt,?_⟩,(useful_iff.mp ok).1⟩
  rcases Sym2.eq_iff.mp (orient_eq (projectEdge D.π e)) with q|q
  · rw [q.1,q.2];exact ok
  rw [q.1,q.2,show (unitW : Weight V) = undirected (fun _ => 1) from rfl,useful_reverse]
  exact ok

theorem cut_completedWord (real : cut_Realizes X f b hd t D) (g : Seg D K u p)
    (ep : endsAt D.G D.π p uv) (top : Top D p e) :
    ∃ w : List V, w.length = p.length+1 ∧ chainEdges w = p.map (projectEdge D.π) ∧
      completed b k (cut_post X f b hd t (projectEdge D.π e)) (projectEdge D.π e) w uv.1 uv.2 := by
  obtain ⟨len,_,inside,_⟩ := info D g
  obtain ⟨x,y,T,rfl⟩ := ep
  obtain ⟨l,sz,last,list⟩ := follow D T
  let a := projectEdge D.π e
  have eg := D.inc _ (inside e top.1)
  have m := Length.cut_input X f b hd t eg
  have cut_sub : ∀ z ∈ p, projectEdge D.π z ∈ cut_post X f b hd t a := by
    intro z hz
    have le := top.2 z hz
    unfold cut_post
    rcases le.eq_or_lt with eq|lt
    · rw [D.inj (inside z hz) (inside e top.1) eq]
      exact List.mem_append_right _ (by simp [a])
    rw [real.rank,real.rank] at lt
    exact List.mem_append_left _ (List.mem_toFinset.mp (((cut_viewAt X f b hd t m).1 _).mpr
      ⟨D.inc _ (inside z hz),lt⟩))
  refine ⟨D.π x::l,by simp [sz],list,rfl,last,by simp;omega,?_,?_,
    locality D (cut_post_prefix X f b hd t eg) real.loc T cut_sub list⟩
  · rw [list]
    exact List.mem_map_of_mem top.1
  apply chain
  · rw [list]
    intro a ha
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ha
    exact cut_sub _ mz
  rw [list]
  intro v hv
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp hv
  have adj := Length.cut_input X f b hd t (D.inc _ (inside z mz))
  rw [eq] at adj
  exact X.simple v v adj rfl
end
end VFTEmulators.Inter
