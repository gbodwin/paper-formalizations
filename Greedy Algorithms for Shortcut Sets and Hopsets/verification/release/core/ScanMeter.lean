import RowMeter
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

def scan := doFor 3 1 width (fun _ => row)
theorem scan_exact (R : RangeOK m c) (empty : ∀ u v : Fin c.n, ¬ selectedAt c m u v) :
    (∀ u v : Fin c.n, selectedAt c (act c scan m) u v ↔ ∃ d < slots m c, oneRow m c d u v) ∧
    time c scan m ≤ 1000000011*(1+slots m c+∑ d ∈ Finset.range (slots m c), nEdges (rowLength m c d)) := by
  have h := space c
  have w : width.eval c m = slots m c :=
    reg_eval (i:=1) (m:=m) h (by decide) (by change slots m c ≤ _;have := R.width;omega)
  let I (k : ℕ) (t : Mem) := Static m c t ∧ ∀ u v : Fin c.n,
    selectedAt c t u v ↔ ∃ d < k, oneRow m c d u v
  let W (d : ℕ) := 1000000000*(1+nEdges (rowLength m c d))
  have step (d : ℕ) (hd : d < slots m c) (t : Mem) (p : I d t) :
      I (d+1) (act c row (setReg c t 3 d)) ∧ time c row (setReg c t 3 d) ≤ W d := by
    let z := setReg c t 3 d
    have s : staticRow m c z d :=
      ⟨p.1.reg h (by decide) (by decide) d,set_small h (hd.trans_le R.width) t (by decide)⟩
    obtain ⟨res,cost⟩ := row_exact R hd s
    refine ⟨⟨s.1.act h _ (by decide +kernel)
      (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide +kernel),?_⟩,cost⟩
    intro u v
    have old : selectedAt c z u v ↔ selectedAt c t u v := by
      unfold selectedAt z setReg;rw [read_other (by decide : 0%256 ≠ 13%256)]
    rw [res,old,p.2]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      exact ⟨d,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases a : i=d
      · subst i;exact Or.inr e
      exact Or.inl ⟨i,by omega,e⟩
  have init : I 0 m := ⟨⟨rfl,fun _ _ _ => rfl⟩,fun u v => by simp [empty u v]⟩
  obtain ⟨p,cost⟩ := bounded_time 3 1 w (by have := R.width;omega) (fun _ => row) I init W step
  refine ⟨p.2,cost.trans ?_⟩
  simp only [W,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,mul_one,show width.work=4 from rfl]
  omega

end ShortcutRAM.Fast
