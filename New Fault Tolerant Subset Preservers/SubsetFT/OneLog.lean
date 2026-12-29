import SubsetFT.Forced
namespace SubsetFT.Windows
open Std Scale
variable {n k : Nat} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {S : Hit.V n}

/-- A deterministic version of the constant probability counting step.
We retain the indices even if several windows are identical. -/
theorem halve {I : Type} (E : List I) (F : I → Hit.V n)
    (large : ∀ i, i ∈ E → (F i).Nodup ∧ k ≤ (F i).length)
    {m : Nat} (hn : 0 < n) (budget : n ≤ m*k) :
    ∃ R : Hit.V n, ∃ M : List I, R.length ≤ m ∧ M.Sublist E ∧
      E.length ≤ 2*M.length ∧ ∀ i, i ∈ M → ∃ x, x ∈ R ∧ x ∈ F i := by
  have h : Hit.Large (E.map F) k := by
    intro D hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact large i hi
  obtain ⟨R,len,b⟩ := Hit.greedy _ h hn m
  let ok := fun i => R.any fun x => (F i).contains x
  let M := E.filter ok
  have small := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left budget n)) b
  rw [Nat.add_mul,← Nat.mul_add] at small
  have le := Nat.le_of_mul_le_mul_left small hn
  unfold Hit.misses at le
  rw [List.filter_map,List.length_map,List.length_map] at le
  change (E.filter (fun i => !ok i)).length + (E.filter (fun i => !ok i)).length ≤ E.length at le
  have add := (List.filter_append_perm ok E).length_eq
  rw [List.length_append] at add
  refine ⟨R,M,len,List.filter_sublist,by unfold M; omega,?_⟩
  intro i hi
  obtain ⟨x,hx,p⟩ := List.any_eq_true.mp (List.mem_filter.mp hi).2
  exact ⟨x,hx,List.contains_iff_mem.mp p⟩

omit [Scale A] in
theorem twoWindows {E : Edges n} (nd : E.Nodup)
    (caps : ∀ e, e ∈ E → ∃ X Y, Capture H w S k e X Y)
    (hn : 0 < n) (budget : n ≤ S.length*k) :
    ∃ U : Hit.V n, U.length ≤ 3*S.length ∧
      ∀ D, ShortStore H w U k D → E.length ≤ 8*D.length := by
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
  obtain ⟨R,M,lr,sub,le,first⟩ := halve E (fun e => (P e).1)
    (fun e h => ⟨(cap e h).1,(cap e h).2.1⟩) hn budget
  obtain ⟨Q,N,lq,sub',le',second⟩ := halve M (fun e => (P e).2)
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

theorem estimate {u m : Nat} (small : u ≤ 3*m) (budget : m*k ≤ 2*n) :
    8*sizeU n u (k+k) ≤ 320*n*m*(5+height n) := by
  have uu := Nat.mul_le_mul_right (k+k) (Nat.mul_le_mul small small)
  rw [Nat.mul_mul_mul_comm 3 m 3 m, Nat.mul_assoc (3*3),Nat.mul_assoc m m (k+k),
    Nat.mul_add m k k, Nat.mul_add m (m*k) (m*k)] at uu
  have lim := Nat.mul_le_mul_left m budget
  rw [Nat.mul_left_comm m 2, Nat.mul_comm m n] at lim
  have first : u*u*(k+k) ≤ 36*(n*m) := by omega
  have aux := Nat.mul_le_mul_right n small
  rw [Nat.mul_assoc 3, Nat.mul_comm m n] at aux
  have f := Nat.mul_le_mul_right (5+height n) first
  have r := Nat.mul_le_mul_right (height n+1) aux
  unfold sizeU
  rw [Nat.mul_comm (5+height n),← Nat.mul_assoc (u*u),← Nat.mul_assoc u n,
    Nat.mul_left_comm u 2 n, Nat.mul_assoc 320 n m, Nat.mul_assoc 320 (n*m)]
  rw [Nat.mul_assoc 36] at f
  rw [Nat.mul_assoc 3, Nat.mul_add (n*m) (height n), Nat.mul_one] at r
  rw [Nat.mul_add (n*m) 5, Nat.mul_comm (n*m) 5] at f ⊢
  omega

/-- Theorem 14, with the simultaneous edge-fault guarantee as well.
The minimum subgraph is taken for the hop-refined metric, then projected. -/
theorem theorem14 (nn : Nonnegative G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w)
    (S : Hit.V n) (nd : S.Nodup) :
    ∃ H, Symm H ∧ AtMost false H (320*n*S.length*(5+height n)) ∧
      Preserves G H w (productPairs S S) (General false) := by
  by_cases empty : S.length = 0
  · have eq := List.eq_nil_of_length_eq_zero empty
    subst S
    refine ⟨fun _ _ => False,fun _ _ h => h.elim,
      ⟨[],fun _ _ h => h.elim,Nat.zero_le _⟩,preserves_of_route (fun _ _ h => h.elim) ?_⟩
    simp [productPairs]
  have sl := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl
  have hn : 0 < n := by omega
  let k := min n (n/S.length+1)
  have lim : k ≤ n := Nat.min_le_left _ _
  have lower : n ≤ S.length*k := by
    have h := Nat.div_add_mod n S.length
    have r := Nat.mod_lt n (show 0 < S.length by omega)
    have p : n ≤ S.length*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ S.length by omega)
    unfold k; cases Nat.le_total n (n/S.length+1) with
    | inl e => rwa [Nat.min_eq_left e]
    | inr e => rw [Nat.min_eq_right e,Nat.mul_succ]; omega
  have upper : S.length*k ≤ 2*n := by
    apply Nat.le_trans (Nat.mul_le_mul_left S.length (Nat.min_le_right n (n/S.length+1)))
    have := Nat.mul_div_le n S.length
    rw [Nat.mul_succ]; omega
  obtain ⟨H,E,sy,pr,ndE,cov,need⟩ := minimal G sym.1 (refineCost w) S
  have pos : Positive H (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn (pr.1 e)))
  have sym' : MetricSymm H (refineCost w) := ⟨sy,fun a b => by simp [refineCost,sym.2 a b]⟩
  obtain ⟨U,len,univers⟩ := twoWindows ndE (fun e h => capture pos pr (need e h) lim) hn lower
  obtain ⟨D,size,store⟩ := all_store pos (fun a h => simple a (pr.1 h)) sym' U (k+k)
  have le := Nat.le_trans (univers D store) (Nat.mul_le_mul_left 8 size)
  exact ⟨H,sy,⟨E,cov,Nat.le_trans le (estimate len upper)⟩,pr.drop⟩
end SubsetFT.Windows
