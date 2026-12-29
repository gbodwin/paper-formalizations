import VFTEmulators.CheckpointFourteen
namespace VFTEmulators
open Live Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {X : Input V} {e : Sym2 V}
  {a : State V} {f k : ℕ} {bonus : Bonus V}

def light (X : Input V) (e : Sym2 V) : Graph V := X.G.filter fun u => X.W u ≤ X.W e

def cutGate (X : Input V) (H : Graph V) (f k : ℕ) (e : Sym2 V) (F : Finset V) :=
  (Finder.capped (light X e) H (orientation e).1 (orientation e).2 k (f/(2*k))).1 = true ∧
  forces (light X e) H unitW f (2*k-1) (orientation e).1 (orientation e).2 F

theorem cutGate_iff {H : Graph V} (hne : (orientation e).1 ≠ (orientation e).2) :
    (∃ F, cutGate X H f k e F) ↔
    (Finder.capped (light X e) H (orientation e).1 (orientation e).2 k (f/(2*k))).1 = true := by
  refine ⟨fun ⟨_,h⟩ => h.1,fun yes => ?_⟩
  by_contra fail
  have no := Finder.no (G := light X e) (H := H) (f := f/(2*k)) (k := k) hne
    (fun F small hx hy => le_of_not_gt fun far => fail ⟨F,yes,
      small.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.mul_div_le f (2*k))),
      hx,hy,by simpa [unitW] using far⟩)
  rw [no] at yes
  contradiction

def cut_step (X : Input V) (f k : ℕ) (bonus : Bonus V) (s : State V) (e : Sym2 V) : State V :=
  let x := (orientation e).1
  let y := (orientation e).2
  if h : ∃ F, cutGate X s.2 f k e F then
    let history := s.1 ++ [e]
    (history, insert e s.2 ∪ bonus history x y h.choose)
  else s

theorem cut_run_inc (es : List (Sym2 V)) (a : State V) :
    a.2 ⊆ (es.foldl (cut_step X f k bonus) a).2 := by
  induction es generalizing a with
  | nil => exact Subset.rfl
  | cons e es ih =>
    refine Subset.trans ?_ (ih (cut_step X f k bonus a e))
    unfold cut_step
    dsimp only
    split
    · exact (subset_insert ..).trans subset_union_left
    exact Subset.rfl

theorem cut_cover (hk : 0 < k) (he : e ∈ X.G) (hne : (orientation e).1 ≠ (orientation e).2)
    (es : List (Sym2 V)) (hm : e ∈ es) (a : State V) :
    covered X.G (es.foldl (cut_step X f k bonus) a).2 (undirected X.W) (f/(2*k)) (2*k-1)
      (orientation e).1 (orientation e).2 := by
  induction es generalizing a with
  | nil => simp at hm
  | cons d es ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · apply covered.mono _ (cut_run_inc es _)
      rename_i e
      intro F hF hx hy
      unfold cut_step
      dsimp only
      split
      · have hg : Adj X.G (orientation e).1 (orientation e).2 :=
          ⟨hne,by rw [orient_eq]; exact he⟩
        have h1 : (1 : ℝ≥0∞) ≤ (↑(2*k-1 : ℕ)) := by exact_mod_cast (by omega : 1 ≤ 2*k-1)
        apply le_trans _ (le_mul_of_one_le_left zero_le h1)
        refine (edge _ hx hy ⟨hne,?_⟩).trans (edge (undirected X.W) hx hy hg)
        rw [orient_eq]
        exact mem_union.mpr (.inl (mem_insert_self ..))
      rename_i skip
      apply prefix_price (A := light X e) (filter_subset ..)
      · intro x y g
        unfold undirected
        rw [orient_eq]
        exact (mem_filter.mp g.2).2
      by_contra bad
      have g : Adj (light X e) (orientation e).1 (orientation e).2 :=
        ⟨hne,by rw [orient_eq];exact mem_filter.mpr ⟨he,le_rfl⟩⟩
      exact skip ((cutGate_iff hne).mpr (Finder.yes g hk hF hx hy bad))
    exact ih h _

def cut_algorithm (X : Input V) (f k b d : ℕ) (coins : PathCoins V d) :=
  (X.order.foldl (cut_step X f k (paths b k d coins)) ([],∅)).2

theorem cut_stretch (X : Input V) (f k b d : ℕ) (hk : 0 < k) (coins : PathCoins V d) :
    Emulator X.G (cut_algorithm X f k b d coins) (undirected X.W) (f/(2*k)) (2*k-1) := by
  apply of_edges (by omega)
  intro F hF x y hx hy h
  have eq := Sym2.eq_iff.mp (orient_eq s(x,y))
  have ne : (orientation s(x,y)).1 ≠ (orientation s(x,y)).2 := by
    rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact h.1
    · exact Ne.symm h.1
  have c : covered X.G (cut_algorithm X f k b d coins) (undirected X.W) (f/(2*k)) (2*k-1)
      (orientation s(x,y)).1 (orientation s(x,y)).2 :=
    cut_cover hk h.2 ne _ (((ordered X.G X.W).2.2 _).mpr h.2) _
  rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at c
  · exact c F hF hx hy
  exact c.rev (fun i j => congrArg X.W Sym2.eq_swap) F hF hx hy
end
end VFTEmulators
