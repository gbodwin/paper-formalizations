import VFTEmulators.CheckpointTwentySix
namespace VFTEmulators
open Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Before running the online scan, choose which ordered lists to count as paths.
At least one orientation of each simple path with distinct ends must be eligible. -/
class PathRule (V : Type) where
  accepts : List V → V → V → Prop
  covers : ∀ p x y, x ≠ y → p.Nodup → accepts p x y ∨ accepts p.reverse y x

def elected (x y : V) := orientation s(x,y) = (x,y)

omit [DecidableEq V] [Fintype V] in
theorem election (x y : V) : elected x y ∨ elected y x := by
  rcases Sym2.eq_iff.mp (orient_eq s(x,y)) with q|q
  · exact Or.inl (Prod.ext q.1 q.2)
  right
  rw [elected,Sym2.eq_swap]
  exact Prod.ext q.1 q.2

omit [DecidableEq V] [Fintype V] in
theorem exclusive {x y : V} (ne : x ≠ y) (h : elected x y) : ¬ elected y x := by
  rw [elected,Sym2.eq_swap,h]
  exact fun eq => ne (Prod.mk.inj eq).1

@[instance_reducible] def convention (V : Type) (simple one : Bool) : PathRule V where
  accepts := fun p x y => (simple → p.Nodup) ∧ (one → elected x y)
  covers := by
    intro p x y _ h
    rcases election x y with l|r
    · exact .inl ⟨fun _ => h,fun _ => l⟩
    exact .inr ⟨fun _ => List.nodup_reverse.mpr h,fun _ => r⟩

def selectedPaths [R : PathRule V] (b k d : ℕ) (coins : PathCoins V d) : Bonus V :=
  fun history x y _ => links fun u v =>
    ∃ p, completed b k history s(x,y) p u v ∧ R.accepts p u v ∧ (coins s(x,y) p).val = 0

def selectedScan [PathRule V] (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k b d : ℕ)
    (coins : PathCoins V d) :=
  greedy G W f (2*k-1) (selectedPaths b k d coins)

theorem selectedStretch [PathRule V] (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k b d : ℕ)
    (hk : 0 < k) (coins : PathCoins V d) :
    Emulator G (selectedScan G W f k b d coins) (undirected W) f (2*k-1) :=
  greedy_stretch G W f (by omega) _

omit [DecidableEq V] [Fintype V] in
theorem chain_end (p : List V) (x y : V) :
    chainEdges (p ++ [x,y]) = chainEdges (p ++ [x]) ++ [s(x,y)] := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases p with
    | nil => rfl
    | cons j p => exact congrArg (s(i,j) :: ·) ih

omit [DecidableEq V] [Fintype V] in
theorem chain_flip (p : List V) :
    chainEdges p.reverse = (chainEdges p).reverse := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases p with
    | nil => rfl
    | cons j p =>
      change chainEdges (i::j::p).reverse = (s(i,j)::chainEdges (j::p)).reverse
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.reverse_cons,← ih,
        List.reverse_cons]
      exact (chain_end p.reverse j i).trans (by rw [Sym2.eq_swap])

omit [Fintype V] in
theorem flip_path {b k : ℕ} {H : List (Sym2 V)} {e : Sym2 V} {p : List V} {x y : V}
    (a : completed b k H e p x y) : completed b k H e p.reverse y x := by
  obtain ⟨u,v,l,m,t,r⟩ := a
  refine ⟨by rwa [List.head?_reverse],by rwa [List.getLast?_reverse],
    by rwa [List.length_reverse],by rwa [chain_flip,List.mem_reverse],
    List.isChain_reverse.mpr (t.imp fun _ _ h => h.rev),?_⟩
  intro i j a b c eq
  have z := congrArg List.reverse eq
  simp [List.append_assoc] at z
  have w := r j.reverse i.reverse c b a z
  rw [Sym2.eq_swap,show s(b,c) = s(c,b) from Sym2.eq_swap]
  exact w.symm

end
end VFTEmulators
