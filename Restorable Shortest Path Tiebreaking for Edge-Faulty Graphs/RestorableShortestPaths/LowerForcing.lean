import RestorableShortestPaths.LowerGraph

namespace RestorableShortestPaths.AppendixTree.Lower
open Comb
variable {ds : List ℕ} {σ χ : ℕ}

def root (p : Leaf ds) : Vertex ds := bound p []
def tip (p : Leaf ds) : Vertex ds := bound p p.word.reverse
def failures (p : Leaf ds) : Route (Vertex ds) := p.faults.map (promote p)

@[simp] theorem root_val (p : Leaf ds) : (root p).val=[] := forget_bound p (supported p (by simp))
@[simp] theorem tip_val (p : Leaf ds) : (tip p).val=p.word.reverse := forget_bound p (supported p (by simp))
theorem root_eq (p q : Leaf ds) : root p=root q := Subtype.ext (by simp)

theorem failures_valid (p : Leaf ds) : Valid (finite ds) (failures p) := by
  have h := (physical_finite p [p]).2.1
  simpa [failures] using h

def toTarget (i : Fin σ) (p : Leaf ds) (x : Fin χ) : Route (Point ds σ χ) :=
  (p.path.map (promote p)).map (arcIn i) ++ [(inside i (tip p),outside x)]

theorem toTarget_walk (i : Fin σ) (p : Leaf ds) (x : Fin χ) :
    Walk ((graph ds σ χ).without ((failures p).map (arcIn i))) (inside i (root p)) (outside x)
      (toTarget i p x) := by
  have hn : ¬p.before p := by rw [rank_before]; exact Nat.lt_irrefl _
  have hw := (lex_union p [p]).mpr (by simpa using hn)
  have hw' : Walk ((restricted ds).without p.faults) [] p.word.reverse p.path := by simpa using hw
  refine (lift i _ (lift_walk p (label_edges p) hw')).append (.single ?_)
  apply (bridge_adj ..).mpr
  change (tip p).val.reverse ∈ _
  simpa using (terminal_iff.mpr ⟨p,rfl⟩ : p.word ∈ terminals ds)

theorem target_length (i : Fin σ) (p : Leaf ds) (x : Fin χ) :
    (toTarget i p x).length=ds.sum+1 := by simp [toTarget,uniform_path_length]

theorem toTarget_short (i : Fin σ) (p : Leaf ds) (x : Fin χ) :
    Shortest ((graph ds σ χ).without ((failures p).map (arcIn i))) (inside i (root p)) (outside x)
      (toTarget i p x) := by
  refine ⟨toTarget_walk i p x,?_⟩
  intro q hw
  have h := walk_level (hw.mono ((graph ds σ χ).without_sub _))
  simpa [target_length,level,inside,outside] using h

noncomputable def penalty : Arc (Point ds σ χ) → ℤ
  | (.inl (_,u),.inr _) | (.inr _,.inl (_,u)) => priority ds u.val.reverse
  | _ => 0

theorem pen_bounds (a : Arc (Point ds σ χ)) : 0 ≤ penalty a ∧ penalty a ≤ ds.prod := by
  obtain ⟨u,v⟩ := a
  rcases u with ⟨i,u⟩|x <;> rcases v with ⟨j,v⟩|y
  · exact ⟨le_rfl,Int.natCast_nonneg _⟩
  · exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (priority_bound _)⟩
  · exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (priority_bound _)⟩
  · exact ⟨le_rfl,Int.natCast_nonneg _⟩

theorem pen_sym (a : Arc (Point ds σ χ)) : penalty a.swap=penalty a := by
  obtain ⟨u,v⟩ := a
  rcases u with ⟨i,u⟩|x <;> rcases v with ⟨j,v⟩|y <;> rfl

theorem inside_cost (i : Fin σ) (r : Route (Vertex ds)) :
    cost (penalty (χ := χ)) (r.map (arcIn i))=0 := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [arcIn,inside,penalty,ih,cost_cons]

theorem approach_cost (i : Fin σ) (v : Vertex ds) (r : Route (Vertex ds)) (x : Fin χ) :
    cost penalty (r.map (arcIn i)++[(inside i v,outside x)]) = priority ds v.val.reverse := by
  rw [cost_append,cost_single,inside_cost,zero_add]
  rfl

theorem survivor {p z : Leaf ds} {v : Vertex ds} {r : Route (Vertex ds)}
    (hz : z.word=v.val.reverse) (hw : Walk ((finite ds).without (failures p)) (root p) v r) :
    ¬p.before z := by
  have w := (forget_walk p hw).reach
  rw [root_val] at w
  have hv : v.val=z.word.reverse := by simp [hz]
  rw [hv] at w
  have w' : Reach ((restricted ds).without ([p].flatMap Leaf.faults)) [] z.word.reverse := by simpa using w
  exact (lex_reachable z [p]).mp w' p List.mem_cons_self

/-- For every leaf and target, that specific leaf-target edge is forced into
the selected sourcewise overlay by at most one edge failure per comb level. -/
theorem forced {E : Route (Point ds σ χ)} {M : ℤ} (i : Fin σ) (p : Leaf ds) (x : Fin χ)
    {r : Route (Point ds σ χ)}
    (hr : Opt ((graph ds σ χ).without ((failures p).map (arcIn i)))
      (SymmetricWeights.weights M penalty E) (inside i (root p)) (outside x) r) :
    Ends r (inside i (tip p)) (outside x) := by
  have hq := toTarget_short i p x
  have len : (toTarget i p x).length=r.length :=
    le_antisymm (hq.min _ hr.shortest.walk) (hr.shortest.min _ hq.walk)
  obtain ⟨v,q,hv,hw,eq⟩ := tight r hr.shortest.walk (by simpa [target_length] using len)
  obtain ⟨z,hz⟩ := terminal_iff.mp hv
  have hle := Nat.le_of_not_gt (fun h => survivor hz hw ((rank_before ..).mpr h))
  have heq : z.rank=p.rank := by
    by_contra hn
    have hzlt : z.rank<p.rank := lt_of_le_of_ne hle hn
    have hlt := priority_strict ((rank_before ..).mpr hzlt)
    have hc : SymmetricWeights.coarse M penalty (toTarget i p x) < SymmetricWeights.coarse M penalty r := by
      unfold SymmetricWeights.coarse
      rw [len]
      rw [add_lt_add_iff_left]
      rw [toTarget,approach_cost,eq,approach_cost,tip_val,List.reverse_reverse,←hz]
      exact_mod_cast hlt
    have contradicts := SymmetricWeights.coarse_lt hq.walk hr.shortest.walk hq.simple hr.shortest.simple
      (E := E) hc
    exact (not_lt_of_ge (hr.min _ hq.walk)) contradicts
  obtain rfl := rank_injective heq
  have hv' : v=tip z := Subtype.ext (by simp [hz])
  exact ⟨q.map (arcIn i),hv' ▸ eq⟩

end RestorableShortestPaths.AppendixTree.Lower
