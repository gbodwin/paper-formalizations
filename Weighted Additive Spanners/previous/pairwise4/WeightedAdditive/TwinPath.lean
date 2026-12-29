import WeightedAdditive.Labels
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "G" => graph m d k
local notation "H" => kept m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

theorem along (i : I) : ∃ A Z, Path G H s (v i) ((i.val:ℝ)+1) (i.val+1) A Z := by
  induction i using Fin.induction with
  | zero =>
    have q := absent (d := d) (k := k) (Lost.start (m := m))
    simpa only [miss,q.2.1,↓reduceIte,Fin.val_zero,Nat.cast_zero,zero_add,Nat.zero_add]
      using (show ∃ A Z, Path G H s (v 0) 1 (miss H s(s,v 0)) A Z from ⟨_,_,Path.single q.1⟩)
  | succ i ih =>
    obtain ⟨A,Z,p⟩ := ih
    have q := absent (d := d) (k := k) (Lost.step i.castSucc i.succ rfl)
    have e : Path G H (v i.castSucc) (v i.succ) 1 1 {s(v i.castSucc,v i.succ)}
        {v i.castSucc,v i.succ} := by
      simpa only [graph,Sym2.lift_mk,cost,miss,q.2.1,↓reduceIte] using (Path.single (F := H) q.1)
    simpa only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] using
      (show ∃ B T, Path G H s (v i.succ) ((i.castSucc.val:ℝ)+1+1) (i.castSucc.val+1+1) B T
        from ⟨_,_,p.append e⟩)

theorem path : ∃ A Z, Path G H s t (dist G s t) (m+2) A Z ∧
    ¬Can G H s t (dist G s t + 4*(G).W) := by
  obtain ⟨A,Z,p⟩ := along (d := d) (k := k) (Fin.last m)
  have q := absent (d := d) (k := k) (Lost.stop (m := m))
  have e : Path G H (v (Fin.last m)) t 1 1 {s(v (Fin.last m),t)} {v (Fin.last m),t} := by
    simpa only [graph,Sym2.lift_mk,cost,miss,q.2.1,↓reduceIte] using (Path.single (F := H) q.1)
  have way := p.append e
  rw [Fin.val_last,show M+1+1=M+2 by ring] at way
  have eq : dist G s t = M+2 := by
    apply le_antisymm way.lower
    have h := potential left leftG (exactRoute ⟨_,way.use way.sub⟩)
    simp only [left,zero_add] at h
    exact h
  rw [eq]
  refine ⟨_,_,way,?_⟩
  intro small
  have bad := potential far farH small
  change 5*W ≤ 0 + (M+2+4*W) at bad
  linarith

theorem leftNear (i : I) (j : Fin d) : near G H s (x i j) := by
  have p := (edge (m := m) (d := d) (k := k) .as').rev.add (edge (.ac i))
  refine ⟨c i,mem_undirected.mpr (.inl (.xc i j)),attained leftG subset p ?_⟩
  simp only [left,cost]
  linarith

theorem rightNear (i : I) (j : Fin d) : near G H t (x i j) := by
  have p := (edge (m := m) (d := d) (k := k) .bt).rev.add (edge (.be i))
  refine ⟨e i,mem_undirected.mpr (.inl (.xe i j)),attained rightG subset p ?_⟩
  simp only [right,cost]
  linarith

theorem leftZ (j : Fin k) : near G H s (z j) := by
  have p := (edge (m := m) (d := d) (k := k) .as').rev.add (edge .al)
  refine ⟨l,mem_undirected.mpr (.inl (.zl j)),attained leftG subset p ?_⟩
  simp only [left,cost]
  linarith

theorem rightZ (j : Fin k) : near G H t (z j) := by
  have p := (edge (m := m) (d := d) (k := k) .bt).rev.add (edge .br)
  refine ⟨r,mem_undirected.mpr (.inl (.zr j)),attained rightG subset p ?_⟩
  simp only [right,cost]
  linarith


end WA.NearExample
