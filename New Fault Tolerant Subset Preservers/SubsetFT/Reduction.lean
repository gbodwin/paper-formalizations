import SubsetFT.VertexWindows
namespace SubsetFT.Reduction
open Std Scale Select Review
variable {n k : Nat} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {S : Hit.V n}

/-- A deterministic version of the constant probability counting step.
We retain the indices even if several windows are identical. -/
theorem fraction {I : Type} (E : List I) (F : I → Hit.V n)
    (large : ∀ i, i ∈ E → (F i).Nodup ∧ k ≤ (F i).length)
    {m : Nat} (hn : 0 < n) (budget : n ≤ 12*(m*k)) :
    ∃ R : Hit.V n, ∃ M : List I, R.length ≤ m ∧ M.Sublist E ∧
      E.length ≤ 13*M.length ∧ ∀ i, i ∈ M → ∃ x, x ∈ R ∧ x ∈ F i := by
  have h : Hit.Large (E.map F) k := by
    intro D hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact large i hi
  obtain ⟨R,len,b⟩ := Hit.greedy _ h hn m
  let ok := fun i => R.any fun x => (F i).contains x
  let M := E.filter ok
  let miss := (Hit.misses (E.map F) R).length
  have le : 13*miss ≤ 12*(E.map F).length := by
    have h := Nat.mul_le_mul_right miss budget
    change (n+m*k)*miss ≤ n*(E.map F).length at b
    rw [Nat.add_mul] at b
    rw [Nat.mul_assoc] at h
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_left_comm n 13,Nat.mul_left_comm n 12]
    omega
  unfold miss Hit.misses at le
  rw [List.filter_map,List.length_map,List.length_map] at le
  change 13*(E.filter (fun i => !ok i)).length ≤ 12*E.length at le
  have add := (List.filter_append_perm ok E).length_eq
  rw [List.length_append] at add
  refine ⟨R,M,len,List.filter_sublist,by unfold M; omega,?_⟩
  intro i hi
  obtain ⟨x,hx,p⟩ := List.any_eq_true.mp (List.mem_filter.mp hi).2
  exact ⟨x,hx,List.contains_iff_mem.mp p⟩

omit [Scale A] in
theorem twoWindows {E : Edges n} (nd : E.Nodup)
    (caps : ∀ e, e ∈ E → ∃ X Y, Capture H w S k e X Y)
    (hn : 0 < n) (budget : n ≤ 12*(S.length*k)) :
    ∃ U : Hit.V n, U.length ≤ 3*S.length ∧
      ∀ D, ShortStore H w U k D → E.length ≤ 338*D.length := by
  classical
  have both : ∀ e, ∃ P : Hit.V n × Hit.V n, e ∈ E → Capture H w S k e P.1 P.2 := by
    intro e
    by_cases h : e ∈ E
    · obtain ⟨X,Y,c⟩ := caps e h
      exact ⟨(X,Y),fun _ => c⟩
    · exact ⟨([],[]),fun he => False.elim (h he)⟩
  let P := fun e => Classical.choose (both e)
  have cap : ∀ e, e ∈ E → Capture H w S k e (P e).1 (P e).2 :=
    fun e => Classical.choose_spec (both e)
  obtain ⟨R,M,lr,sub,le,first⟩ := fraction E (fun e => (P e).1)
    (fun e h => ⟨(cap e h).1,(cap e h).2.1⟩) hn budget
  obtain ⟨Q,N,lq,sub',le',second⟩ := fraction M (fun e => (P e).2)
    (fun e h => ⟨(cap e (sub.subset h)).2.2.1,(cap e (sub.subset h)).2.2.2.1⟩) hn budget
  let U := S ++ (R ++ Q)
  refine ⟨U,by unfold U; rw [List.length_append,List.length_append]; omega,?_⟩
  intro D store
  have inc : N ⊆ D ++ D.map Prod.swap := by
    intro e he
    obtain ⟨x,hx,a⟩ := first e (sub'.subset he)
    obtain ⟨y,hy,b⟩ := second e he
    exact (cap e (sub.subset (sub'.subset he))).2.2.2.2 U D
      (fun _ h => List.mem_append_left _ h)
      ⟨x,List.mem_append_right _ (List.mem_append_left _ hx),a⟩
      ⟨y,List.mem_append_right _ (List.mem_append_right _ hy),b⟩ store
  have count := ((nd.sublist sub).sublist sub').length_le_of_subset inc
  rw [List.length_append,List.length_map] at count
  omega

def ShortUnion (H : Rel n) (w : Cost n A) (U : Hit.V n) : Rel n :=
  fun i j => ∃ s t f l, s ∈ U ∧ t ∈ U ∧ single false true f ∧ Pick (cut H f) w s t l ∧
      l.length ≤ n/U.length ∧ Arc s l i j

theorem subset15 (pos : Positive H w) (simple : ∀ i, ¬H i i) (sym : MetricSymm H w)
    (un : Unique H w) (U : Hit.V n) (nd : U.Nodup) :
    AtMost false (ShortUnion H w U) (320*n*U.length*(5+height n)) := by
  obtain ⟨E,cov,k⟩ := lemma15 pos simple sym un U nd
  refine ⟨E,?_,k⟩
  rintro i j ⟨s,t,f,l,a,b,h,r,len,e⟩
  exact cov ⟨s,t,f,l,a,b,.inl h,r,len,e⟩

/-- Deterministic reduction at the actual enlarged-set cutoff. The hypothesis
is the short union bound on symmetric subgraphs with hop-refined costs. -/
theorem claim16 (nn : Nonnegative G w) (sy : Symm G) (C : Nat)
    (short : ∀ H, Sub H G → Symm H → ∀ U : Hit.V n, U.Nodup →
      AtMost false (ShortUnion H (refineCost w) U) (C*n*U.length))
    (S : Hit.V n) :
    ∃ H, Symm H ∧ AtMost false H ((1014*C+6)*n*S.length) ∧
      Preserves G H w (productPairs S S) (single false true) := by
  by_cases empty : S.length = 0
  · have := List.eq_nil_of_length_eq_zero empty
    subst S
    exact ⟨fun _ _ => False,fun _ _ h => h.elim,⟨[],fun _ _ h => h.elim,Nat.zero_le _⟩,
      preserves_of_route (fun _ _ e => e.elim) (by simp [productPairs])⟩
  by_cases dense : n ≤ 6*S.length
  · refine ⟨G,sy,⟨cross (List.finRange n) (List.finRange n),
      fun _ _ _ => .inl (cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩),?_⟩,
      fun _ _ h => h,fun _ _ _ _ _ _ => Iff.rfl⟩
    rw [cross_len,List.length_finRange,Nat.mul_right_comm (1014*C+6)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans dense (Nat.mul_le_mul_right _ (show 6 ≤ 1014*C+6 by omega)))
  have hn : 0 < n := by omega
  let k := n/(6*S.length)
  have pk : 0 < k := (Nat.le_div_iff_mul_le (by omega : 0 < 6*S.length)).mpr (by omega)
  have sm : 6*(S.length*k) ≤ n := by
    rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have budget : n ≤ 12*(S.length*k) := by
    have e : n < (k+1)*(6*S.length) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*S.length)).mp (Nat.lt_succ_self k)
    have h := Nat.mul_le_mul_left S.length (show k+1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm S.length 2] at h
    rw [Nat.mul_comm, Nat.mul_assoc] at e
    omega
  obtain ⟨H,E,sym,pr,nd,cov,need⟩ := minimal G sy (refineCost w) S
  have pos : Positive H (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn (pr.1 e)))
  obtain ⟨U,len,key⟩ := twoWindows nd
    (fun e h => capture pos pr (need e h) (Nat.div_le_self _ _)) hn budget
  obtain ⟨V,nv,m⟩ := prune (fun _ => True) U
  have lv := Nat.le_trans (nv.length_le_of_subset (l₂ := U) (fun _ h => ((m _).mp h).1)) len
  obtain ⟨D,cd,ld⟩ := short H pr.1 sym V nv
  have ok : ShortStore H (refineCost w) U k D := by
    intro s t hs ht f hf l r z i j edge
    have hv : 0 < V.length := List.length_pos_of_mem ((m s).mpr ⟨hs,trivial⟩)
    have bound : l.length ≤ n/V.length := by
      apply (Nat.le_div_iff_mul_le hv).mpr
      apply Nat.le_trans (Nat.mul_le_mul z lv)
      rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_add]
      omega
    exact (cd (u := i) (v := j) ⟨s,t,f,l,(m s).mpr ⟨hs,trivial⟩,(m t).mpr ⟨ht,trivial⟩,
      hf,r,bound,edge⟩).imp id (fun h => h.2)
  refine ⟨H,sym,⟨E,cov,?_⟩,pr.drop⟩
  have h := Nat.le_trans (key D ok) (Nat.mul_le_mul_left 338 (Nat.le_trans ld (Nat.mul_le_mul_left _ lv)))
  rw [Nat.mul_left_comm (C*n) 3] at h
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 1014, Nat.mul_assoc 1014]
  omega
end SubsetFT.Reduction

namespace SubsetFT.Reduction
open Select Review Std Scale
variable {n : Nat} {s t : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

omit [Scale A] [LE A] in
theorem dropList {l : Hit.V n} {a : Refined A} (r : route H (refineCost w) t s l a) :
    route H w t s l a.cost := by
  induction l generalizing s a with
  | nil =>
    rw [route] at r ⊢
    exact ⟨r.1,by rw [r.2];rfl⟩
  | cons y l ih =>
    rw [route] at r ⊢
    obtain ⟨e,b,q,rfl⟩ := r
    exact ⟨e,b.cost,ih q,rfl⟩

omit [Scale A] in
theorem refinedUnique (un : Unique G w) (sub : Sub H G) : Unique H (refineCost w) := by
  intro J sm s t l k a opt p q
  apply un (H := J) (fun _ _ e => sub (sm e)) _ (dropList p) (dropList q)
  refine ⟨opt.1.drop,?_⟩
  intro b r
  obtain ⟨_,z,rfl⟩ := r.lift
  exact (opt.2 z).1

theorem apply15 (pos : Positive G w) (simple : ∀ i, ¬G i i)
    (sym : MetricSymm G w) (un : Unique G w) (S : Hit.V n) :
    ∃ H, Symm H ∧ AtMost false H ((1014*(320*(5+height n))+6)*n*S.length) ∧
      Preserves G H w (productPairs S S) (single false true) := by
  apply claim16 (G := G) (w := w) (fun _ _ h => nonneg pos h) sym.1
  intro H sub sy U nd
  have p : Positive H (refineCost w) := fun _ _ h k => pos (sub h) k.1
  have m : MetricSymm H (refineCost w) := ⟨sy,fun i j => by simp [refineCost,sym.2 i j]⟩
  have eq : 320*(5+height n)*n*U.length = 320*n*U.length*(5+height n) := by ac_rfl
  rw [eq]
  exact subset15 p (fun i e => simple i (sub e)) m (refinedUnique un sub) U nd
end SubsetFT.Reduction
