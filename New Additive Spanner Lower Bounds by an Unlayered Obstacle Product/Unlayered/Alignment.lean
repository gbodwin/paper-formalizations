import Unlayered.Contraction
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
variable (C : Config) (H : SimpleGraph C.Node) (a : C.Demand)

def Prefix (o : C.O) (s : C.I) (n : ℕ) :=
  ∃ k ≤ len C.ho a, o = C.loc a k ∧
  ∃ (f : ℕ → C.LocalWalk a) (g : C.innerGraph.Walk (C.input a) s),
    (∀ i < k, C.InCopy a i (f i) H) ∧
    (∀ e ∈ g.edges, Sym2.map (C.inside o) e ∈ edges H) ∧
    (∑ i ∈ range k, (f i).length) + k*(C.m+1) + g.length ≤ n

theorem vertex_unique {a b : C.Demand} {i j : ℕ} (hi : i ≤ len C.ho a)
    (hj : j ≤ len C.ho b) (h : C.loc a i = C.loc b j) (he : a.2 = b.2) :
    a = b ∧ i = j := by
  obtain ⟨ha,ha'⟩ := coords C.ho a hi
  obtain ⟨hb,hb'⟩ := coords C.ho b hj
  unfold loc at h
  rw [h,he] at ha ha'
  obtain ⟨eq,hx,hy⟩ := Base.origin
    (by unfold x; omega : 1 ≤ x a.1.val)
    (by unfold x; omega : 1 ≤ x b.1.val)
    a.1.property.1 b.1.property.1 (C.ho.shape _ b.2.property).1
    (ha.symm.trans hb) (ha'.symm.trans hb')
  exact ⟨Prod.ext (Subtype.ext (Grid.ext _ _ hx hy)) he,Int.ofNat_inj.mp eq⟩

theorem origin_prefix : C.Prefix H a (C.loc a 0) (C.input a) 0 := by
  refine ⟨0,Nat.zero_le _,rfl,fun _ => walk C.hi (C.label a),.nil,?_,?_,?_⟩
  · intro i hi; omega
  · simp
  · simp

theorem extend_inner {o : C.O} {s t : C.I} {n : ℕ} (h : C.Prefix H a o s n)
    (e : C.innerGraph.Adj s t) (he : H.Adj (C.inside o s) (C.inside o t)) :
    C.Prefix H a o t (n+1) := by
  obtain ⟨k,hk,ho,f,g,hf,hg,hn⟩ := h
  refine ⟨k,hk,ho,f,g.append e.toWalk,hf,?_,?_⟩
  · intro ed hed
    rw [Walk.edges_append, List.mem_append] at hed
    rcases hed with hh|hh
    · exact hg ed hh
    · simp only [Adj.toWalk,Walk.edges_cons,Walk.edges_nil,List.mem_singleton] at hh
      subst ed
      exact mem_edgeFinset.mpr ((H.mem_edgeSet).mpr he)
  · rw [Walk.length_append]
    simp only [Adj.toWalk,Walk.length_cons,Walk.length_nil]
    omega

theorem extend_forward {b : C.Demand} {j n : ℕ} (hj : j < len C.ho b)
    (h : C.Prefix H a (C.loc b j) (C.output b) n) (he : b.2 = a.2) :
    C.Prefix H a (C.loc b (j+1)) (C.input b) (n+(C.m+1)) := by
  obtain ⟨k,hk,ho,f,g,hf,hg,hn⟩ := h
  obtain ⟨rfl,rfl⟩ := C.vertex_unique hj.le hk ho he
  let f' : ℕ → C.LocalWalk b := fun i => if i = j then g else f i
  refine ⟨j+1,hj,rfl,f',.nil,?_,by simp,?_⟩
  · intro i hi
    by_cases hi' : i = j
    · subst i; simpa only [f',ite_true,InCopy] using hg
    · simpa only [f',ite_eq_right hi'] using hf i (by omega)
  · have hh : ∑ i ∈ range j, (f' i).length = ∑ i ∈ range j, (f i).length := by
      apply sum_congr rfl
      intro i hi
      rw [show f' i = f i by exact ite_eq_right (mem_range.mp hi).ne]
    rw [sum_range_succ,hh,show f' j = g by simp [f'],Walk.length_nil,Nat.succ_mul]
    omega

theorem prefix_finish {n : ℕ}
    (h : C.Prefix H a (C.loc a (len C.ho a)) (C.input a) n) :
    C.Aligned a H n := by
  obtain ⟨k,hk,ho,f,g,hf,_,hn⟩ := h
  have he := (C.vertex_unique le_rfl hk ho rfl).2
  subst k
  exact ⟨f,hf,by omega⟩

end Unlayered.Product.Config
