import MatchingTransfer
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}

variable {b q : Nat}

theorem group (ph : 0<b) (pn : 0<n) (cover : ∀ i∈t, h i<n) (many : n*b≤t.length) :
    ∃ w : List X, ∃ c, w.Sublist t ∧ w.length=b ∧ ∀ i∈w, h i=c := by
  have existsClass : ∃ c∈List.range n, b≤mass t h c := by
    apply Classical.byContradiction
    intro no
    have cap := capacity t h (List.range n) (b-1) (fun i j => List.mem_range.mpr (cover i j))
      (fun c j => by have z : ¬b≤mass t h c := fun e => no ⟨c,j,e⟩;omega)
    rw [List.length_range,Nat.mul_sub,Nat.mul_one] at cap
    have := Nat.mul_pos pn ph
    omega
  obtain ⟨c,_,high⟩ := existsClass
  let l := select t (fun i => h i=c)
  change b≤l.length at high
  refine ⟨l.take b,c,(List.take_sublist _ _).trans sub,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left high]
  exact fun _ i => (sel.mp ((List.take_sublist b l).subset i)).2

theorem joinMass {v w : List X} {r : X → Nat} (d : ∀ i∈w, i∉v)
    (old : ∀ i∈v, r i<q) (len : w.length=b)
    (regular : ∀ c, c<q → mass v r c=b) (c : Nat) (hc : c<q+1) :
    mass (w++v) (fun i => if i∈w then q else r i) c=b := by
  let z := fun i => if i∈w then q else r i
  have fix : select v (fun i => z i=c) = select v (fun i => r i=c) := by
    apply List.filter_congr
    intro i m
    have no : i∉w := fun j => d i j m
    simp [z,no]
  change (select (w++v) (fun i => z i=c)).length=b
  have split : select (w++v) (fun i => z i=c) =
      select w (fun i => z i=c) ++ select v (fun i => z i=c) := List.filter_append _ _
  rw [split,fix]
  by_cases eq : q=c
  · subst c
    have a : select w (fun i => z i=q)=w := by
      apply List.filter_eq_self.mpr
      intro i m; simp [z,m]
    have e : select v (fun i => r i=q)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i m; simp [Nat.ne_of_lt (old i m)]
    rw [a,e,List.append_nil,len]
  have a : select w (fun i => z i=c)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i m; simp [z,m,eq]
  rw [a,List.nil_append]
  exact regular c (by omega)

theorem chunks (ph : 0<b) (pn : 0<n) (nd : t.Nodup) (cover : ∀ i∈t, h i<n)
    (many : n*b+q*b≤t.length) :
    ∃ (l : List X) (r : X → Nat), l.Nodup ∧ l⊆t ∧ (∀ i∈l, r i<q) ∧
    (∀ i∈l, ∀ j∈l, r i=r j → h i=h j) ∧ ∀ c, c<q → mass l r c=b := by
  induction q generalizing t with
  | zero => exact ⟨[],h,by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨w,c,j,len,same⟩ := group ph pn cover (by omega)
    let u := select t (fun i => i∉w)
    have enough : n*b+q*b≤u.length := by
      have fit : t⊆w++u := by
        intro i m
        by_cases a : i∈w
        · exact List.mem_append_left _ a
        exact List.mem_append_right _ (sel.mpr ⟨m,a⟩)
      have bnd := nd.length_le_of_subset fit
      rw [List.length_append] at bnd
      omega
    obtain ⟨v,r,nv,vs,old,block,reg⟩ := ih (sub.nodup nd)
      (fun _ i => cover _ (sel.mp i).1) enough
    have sep : ∀ i∈w, i∉v := fun _ m j => (sel.mp (vs j)).2 m
    refine ⟨w++v,fun i => if i∈w then q else r i,List.nodup_append.mpr
      ⟨j.nodup nd,nv,fun _ m _ k e => sep _ m (e.symm ▸ k)⟩,
      List.append_subset.mpr ⟨j.subset,fun _ k => (sel.mp (vs k)).1⟩,?_,?_,
      joinMass sep old len reg⟩
    · intro i m
      rcases List.mem_append.mp m with a|a
      · simp [a]
      have no := (sel.mp (vs a)).2
      simp only [no, ite_false]
      exact Nat.lt_succ_of_lt (old _ a)
    intro i m k z eq
    rcases List.mem_append.mp m with a|a <;> rcases List.mem_append.mp z with b|b
    · exact (same _ a).trans (same _ b).symm
    · simp [a,(sel.mp (vs b)).2] at eq
      have := old _ b
      omega
    · simp [b,(sel.mp (vs a)).2] at eq
      have := old _ a
      omega
    · simp [(sel.mp (vs a)).2,(sel.mp (vs b)).2] at eq
      exact block _ a _ b eq
end Bridge.Clean.Matching
