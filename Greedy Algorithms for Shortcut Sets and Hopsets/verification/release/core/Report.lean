import PortRun
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

open ChainUnion ChainNormalization DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking
variable {G : Fin c.n → Fin c.n → Prop} {C : Fin l → Chain G}

def pack {n : ℕ} (q : Fin n × Fin n) := q.1.val*n+q.2.val
def stream (c : Config) (m : Mem) := execute c scan m []

theorem decode_address (h : j < k*k) : ∃ e : Fin k × Fin k, pack e = j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro p;subst k;simp at h)
  exact ⟨(⟨j/k,(Nat.div_lt_iff_lt_mul hk).mpr h⟩,⟨j%k,Nat.mod_lt _ hk⟩),
    by simp only [pack,Nat.mul_comm (j/k),Nat.div_add_mod]⟩

theorem result_stream (P : Encodes m C) (hl : l ≤ c.n)
    (empty : ∀ u v : Fin c.n, ¬ selectedAt c m u v)
    (dis : Pairwise (fun i j => Disjoint (C i).support (C j).support)) :
    let z := stream c m
    z.ram = act c scan m ∧ z.out.Nodup ∧ z.out.toFinset = (output C).image pack ∧
    z.out.length = (output C).card ∧ z.cost ≤ 9000000099*(1+l+(output C).card) ∧
    ((∀ d, 2 ≤ (C d).length) → z.cost ≤ 18000000198*(1+(output C).card)) := by
  have init : Tracks c m [] := by
    refine ⟨by simp,fun j => ?_⟩
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨p,h⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := decode_address p
    exact empty u v h
  have run := observe_run c scan (by decide +kernel) [] init
  have t := run.exactOut
  obtain ⟨ok,timeBound,_⟩ := super_shortcuts P hl empty dis
  have eq : (stream c m).ram = act c scan m := run.eq
  have words : (stream c m).out.toFinset = (output C).image pack := by
    ext j
    rw [List.mem_toFinset,Finset.mem_image]
    change j ∈ (execute c scan m []).out ↔ _
    rw [t.mem,run.eq]
    constructor
    · rintro ⟨p,h⟩
      obtain ⟨⟨u,v⟩,rfl⟩ := decode_address p
      exact ⟨(u,v),(ok u v).mp h,rfl⟩
    rintro ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨packed u.isLt v.isLt,(ok u v).mpr h⟩
  have inj : Function.Injective (pack (n:=c.n)) := by
    rintro ⟨u,v⟩ ⟨x,y⟩ h
    obtain ⟨a,b⟩ := (distinct v.isLt y.isLt).mp h
    exact Prod.ext (Fin.ext a) (Fin.ext b)
  have price : (stream c m).cost ≤ 9*time c scan m := run.bound
  have nd : (stream c m).out.Nodup := t.unique
  refine ⟨eq,nd,words,?_,price.trans (by omega),fun long => price.trans ?_⟩
  · rw [← List.toFinset_card_of_nodup nd,words,Finset.card_image_of_injective _ inj]
  have := nontrivial_cost P empty dis long
  omega

end ShortcutRAM.Fast
