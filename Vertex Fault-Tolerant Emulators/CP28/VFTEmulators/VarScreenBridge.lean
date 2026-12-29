import VFTEmulators.VarOnlineBuckets
namespace VFTEmulators.Inter
open Finset Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k)
local notation "S" => var_span X f b hd t
variable {X f b hd t}
variable {D : View B (var_span X f b hd t) k} {C : Length.Code V}
  {p l r : Word B} {u : ℕ} {a e : Sym2 B} {uv : V × V} {K : Word B → Prop}


theorem var_sees (real : var_Realizes X f b hd t D) (inc : C.1 ⊆ S)
    (cap : Captured D C a uv) :
    screen X k C (projectEdge D.π a) uv.1 uv.2 ∧ uv.1 ≠ uv.2 := by
  obtain ⟨v,w,h,_,ep,held,e,top,lt,marked⟩ := cap
  have m := (info D h).2.2.1 e top.1
  have he := Length.var_input X f b hd t (D.inc e m)
  let J := Length.prior X C (projectEdge D.π e)
  have var_sub : J ⊆ (var_pre X f b hd t (projectEdge D.π e)).2 := by
    intro x hx
    obtain ⟨mem,old⟩ := mem_filter.mp hx
    exact (Length.var_sub X f b hd t _).2 (((var_viewAt X f b hd t he).1 x).mpr ⟨inc mem,old⟩)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem top.1
  have route : ∀ x ∈ l ++ r, projectEdge D.π x ∈ J := by
    intro x hx
    have small := Inter.before D h top x hx
    rw [real.rank,real.rank] at small
    have inside : x ∈ l ++ e::r := by rcases List.mem_append.mp hx with z|z <;> simp [z]
    exact mem_filter.mpr ⟨held x inside,small⟩
  have ok := usable D (var_liftRecord real) h top ep var_sub route
  rw [real.rank,real.rank] at lt
  refine ⟨⟨projectEdge D.π e,D.F e,marked,lt,?_⟩,(useful_iff.mp ok).1⟩
  rcases Sym2.eq_iff.mp (orient_eq (projectEdge D.π e)) with q|q
  · rw [q.1,q.2];exact ok
  rw [q.1,q.2,useful_reverse]
  exact ok

theorem var_completedWord (real : var_Realizes X f b hd t D) (g : Seg D K u p)
    (ep : endsAt D.G D.π p uv) (top : Top D p e) :
    ∃ w : List V, w.length = p.length+1 ∧ chainEdges w = p.map (projectEdge D.π) ∧
      completed b k (var_post X f b hd t (projectEdge D.π e)) (projectEdge D.π e) w uv.1 uv.2 := by
  obtain ⟨len,_,inside,_⟩ := info D g
  obtain ⟨x,y,T,rfl⟩ := ep
  obtain ⟨l,sz,last,list⟩ := follow D T
  let a := projectEdge D.π e
  have eg := D.inc _ (inside e top.1)
  have m := Length.var_input X f b hd t eg
  have var_sub : ∀ z ∈ p, projectEdge D.π z ∈ var_post X f b hd t a := by
    intro z hz
    have le := top.2 z hz
    unfold var_post
    rcases le.eq_or_lt with eq|lt
    · rw [D.inj (inside z hz) (inside e top.1) eq]
      exact List.mem_append_right _ (by simp [a])
    rw [real.rank,real.rank] at lt
    exact List.mem_append_left _ (List.mem_toFinset.mp (((var_viewAt X f b hd t m).1 _).mpr
      ⟨D.inc _ (inside z hz),lt⟩))
  refine ⟨D.π x::l,by simp [sz],list,rfl,last,by simp;omega,?_,?_,
    locality D (var_post_prefix X f b hd t eg) real.loc T var_sub list⟩
  · rw [list]
    exact List.mem_map_of_mem top.1
  apply chain
  · rw [list]
    intro a ha
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ha
    exact var_sub _ mz
  rw [list]
  intro v hv
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp hv
  have adj := Length.var_input X f b hd t (D.inc _ (inside z mz))
  rw [eq] at adj
  exact X.simple v v adj rfl
end
end VFTEmulators.Inter
