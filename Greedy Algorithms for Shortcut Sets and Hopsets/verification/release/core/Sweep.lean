import Cell
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

def tested (f : Flow (graph c) k i) (j : ℕ) : Tests c := fun x y =>
  (addr c x y < j ∧ f.amount x y < capacity (graph c) k x y) ∨
  (addr c y x < j ∧ 0 < f.amount y x)

def sweep := doFor 5 4 nodes fun a => doFor 6 4 nodes (cell a)

theorem cell_scan (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (opt : f.IsMinCost) (s : Scan f m t (tested f (addr c x y)))
    (ex : register t 5 = loc x) (ey : register t 6 = loc y) :
    Scan f m (act c (cell (r 5) (r 6)) t) (tested f (addr c x y+1)) := by
  have h := space c
  have l := h.fits (loc_fits c x)
  have j := h.fits (loc_fits c y)
  let p := forward (r 5) (r 6)
  have a := forward_scan ok hn ac hk opt s.good (x:=x) (y:=y)
    (reg_of h (by decide) ex l) (reg_of h (by decide) ey j)
  have b := reverseArc_scan ok hn ac hk a.good (x:=x) (y:=y)
    (reg_of h (by decide) ((reg_fixed h p t (by decide)).trans ex) l)
    (reg_of h (by decide) ((reg_fixed h p t (by decide)).trans ey) j)
  rw [cell,seq_act]
  apply s.join (a.join b (T:=fun u v =>
    (u=x ∧ v=y ∧ f.amount x y < capacity (graph c) k x y) ∨
    (u=y ∧ v=x ∧ 0 < f.amount x y)) (fun _ _ e => e))
  rintro u v (⟨le,e⟩|⟨le,e⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt|eq
    · exact Or.inl (.inl ⟨lt,e⟩)
    obtain ⟨rfl,rfl⟩ := (addr_inj _ _ _ _).mp eq
    exact Or.inr (.inl ⟨rfl,rfl,e⟩)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt|eq
  · exact Or.inl (.inr ⟨lt,e⟩)
  obtain ⟨rfl,rfl⟩ := (addr_inj _ _ _ _).mp eq
  exact Or.inr (.inr ⟨rfl,rfl,e⟩)

theorem scan_all (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (opt : f.IsMinCost) (g : Good f m) :
    Scan f m (act c sweep m) f.residual := by
  have h := space c
  suffices Scan f m (act c sweep m) (tested f (dim c*dim c)) by
    refine ⟨this.good,this.lower,fun a b e => this.done a b ?_⟩
    exact e.imp (fun z => ⟨packed (loc_lt a) (loc_lt b),z⟩)
      (fun z => ⟨packed (loc_lt b) (loc_lt a),z⟩)
  apply dim_loop 5 (fun a => doFor 6 4 nodes (cell a))
    (fun j s => Scan f m s (tested f (j*dim c)))
  · exact ⟨g,fun _ => le_rfl,by simp [tested]⟩
  intro a ha s hs
  obtain ⟨x,ex⟩ := loc_all c ⟨a,ha⟩
  change loc x = a at ex;subst a
  rw [Nat.succ_mul]
  apply And.left (b:=register _ 5 = loc x)
  apply dim_loop 6 (cell (r 5)) (fun j t =>
    Scan f m t (tested f (loc x*dim c+j)) ∧ register t 5 = loc x)
  · exact ⟨hs.reg _ _,set_get h (by decide) (loc_fits c x)⟩
  intro b hb t prev
  obtain ⟨y,ey⟩ := loc_all c ⟨b,hb⟩
  change loc y = b at ey;subst b
  have e : register (setReg c t 6 (loc y)) 5 = loc x :=
    (get_other h (by decide) (by decide)).trans prev.2
  exact ⟨cell_scan ok hn ac hk opt (x:=x) (y:=y) (prev.1.reg _ _) e
    (set_get h (by decide) (loc_fits c y)),(reg_fixed h _ _ (by decide)).trans e⟩
end ShortcutRAM.Dense
