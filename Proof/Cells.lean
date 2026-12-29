import Minimum
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

def entry (d : Rows n m) (S : Ids m) (u v : Fin n) : Cell × ℕ :=
  let k := s(u,v)
  let z := lookup d (S.filter (fun e => d.key e = k))
  (if k.IsDiag then none else z.1.map encode, z.2+8)

theorem entry_spec (d : Rows n m) (S : Ids m) (u v : Fin n) :
    (entry d S u v).1 =
      (if (d.skeleton S).Adj u v then some (encode (d.cheapest S s(u,v))) else none) ∧
    (entry d S u v).2 ≤ 12*m+8 := by
  let k := s(u,v)
  have ha : (d.skeleton S).Adj u v ↔ (d.costs S k).Nonempty ∧ ¬ k.IsDiag := by
    rw [← SimpleGraph.mem_edgeSet,Rows.skeleton,LightSpanners.mem_edgeGraph]
    simp [Rows.costs,Finset.filter_nonempty_iff,k]
  obtain ⟨hv,hw⟩ := lookup_spec d (S.filter (fun e => d.key e = k))
  change (if k.IsDiag then none else (lookup d (S.filter (fun e => d.key e = k))).1.map encode) = _ ∧
    (lookup d (S.filter (fun e => d.key e = k))).2+8 ≤ _
  rw [hv,if_congr ha rfl rfl]
  unfold Rows.cheapest answer
  simp only [Rows.costs,k] at *
  constructor
  · split_ifs <;> first | rfl | simp_all
  · omega

def table (d : Rows n m) (S : Ids m) : Matrix n × ℕ :=
  let f := entry d S
  (Vector.ofFn fun u => Vector.ofFn fun v => (f u v).1,
   8*(n+1) + ∑ u, ∑ v, (f u v).2)

theorem table_spec (d : Rows n m) (S : Ids m) :
    (table d S).1 = matrix (d.skeleton S) (d.cheapest S) ∧
    (table d S).2 ≤ 8*(n+1)+n*(n*(12*m+8)) := by
  unfold table matrix
  dsimp only
  constructor
  · simp only [(entry_spec d S _ _).1]
  · apply Nat.add_le_add_left
    have h : ∀ u, ∑ v, (entry d S u v).2 ≤ n*(12*m+8) := by
      intro u
      simpa using sum_le_sum (s:=univ) (fun v _ => (entry_spec d S u v).2)
    simpa using sum_le_sum (s:=univ) (fun u _ => h u)

theorem table_bound (d : Rows n m) (S : Ids m) {z : ℕ} (hn : n+1 ≤ z)
    (hm : m+1 ≤ z) : (table d S).2+8 ≤ 64*z^4 := by
  have hz : 1 ≤ z := by omega
  have hm' : 12*m+8 ≤ 12*z := by omega
  have hn' := power hn hz 4 (by decide)
  have h₁ : n*(n*(12*m+8)) ≤ z*(z*(12*z)) := by gcongr <;> omega
  rw [show z*(z*(12*z)) = 12*z^3 by ring] at h₁
  have h₂ : z^3 ≤ z^4 := Nat.pow_le_pow_right hz (by decide)
  have := (table_spec d S).2
  omega

end LightEFTSpanners.NativeWeighted.Layers.Tariff
