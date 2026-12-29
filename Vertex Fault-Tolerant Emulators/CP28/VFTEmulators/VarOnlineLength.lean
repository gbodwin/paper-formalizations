import VFTEmulators.PathRule
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] {d j : ℕ}
variable (X : Input V) (f k b : ℕ) (base : PathCoins V d) (c : Slice V d j)

def var_move := step X.G (undirected X.W) f (2*k-1) (selectedPaths b k d (plug base c))
def var_before (e : Sym2 V) := (X.past e).foldl (var_move X f k b base c) ([],∅)
def var_finalState := X.order.foldl (var_move X f k b base c) ([],∅)
def var_demand (e : Sym2 V) (F : Finset V) :=
  forces X.G (var_before X f k b base c e).2 (undirected X.W) f (2*k-1)
    (orientation e).1 (orientation e).2 F

def var_offer (check : Sym2 V → V → V → Prop) :=
  univ.filter fun i : Idx V j =>
    i.1 ∈ X.G ∧ (∃ F, var_demand X f k b base c i.1 F) ∧
    ∃ x y, x ≠ y ∧ completed b k ((var_before X f k b base c i.1).1 ++ [i.1])
      i.1 i.2.toList x y ∧ protocol.accepts i.2.toList x y ∧ check i.1 x y

theorem var_actual (hk : 0 < k) :
    (var_finalState X f k b base c).2 = selectedScan X.G X.W f k b d (plug base c) ∧
    Emulator X.G (var_finalState X f k b base c).2 (undirected X.W) f (2*k-1) :=
  ⟨rfl,selectedStretch _ _ _ _ _ _ hk _⟩

theorem var_unaffected (i : Idx V j) (z : Fin (d^j)) (l : List (Sym2 V))
    (no : i.1 ∉ l) (a : State V) :
    l.foldl (var_move X f k b base (Function.update c i z)) a =
    l.foldl (var_move X f k b base c) a := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨ne,out⟩ := not_or.mp (mt List.mem_cons.mpr no)
    have same : plug base (Function.update c i z) e = plug base c e := by
      funext p
      unfold plug
      split
      · rename_i h
        apply congrArg (Fin.cast _)
        apply Function.update_of_ne
        intro eq
        exact ne (congrArg Prod.fst eq).symm
      rfl
    rw [List.foldl_cons,List.foldl_cons,ih out]
    congr 1
    unfold var_move step selectedPaths
    dsimp only
    simp only [orient_eq,same]

theorem var_predictable (check : Sym2 V → V → V → Prop) :
    Bet.Predict (fun i : Idx V j => X.rank i.1)
      (fun c => var_offer X f k b base c check) := by
  intro c i u z le
  simp only [var_offer,mem_filter,mem_univ,true_and]
  by_cases h : i.1 ∈ X.G
  · obtain ⟨_,_,_,_,lt,_⟩ := X.splitAt h
    have eq : var_before X f k b base (Function.update c u z) i.1 =
        var_before X f k b base c i.1 :=
      var_unaffected X f k b base c u z _ (fun m => le.not_gt ((lt u.1).mpr m)) _
    simp only [var_demand,eq]
  simp [h]

theorem var_high (hd : 0 < d) (r : ℕ) :
    ∃ B : Finset (Slice V d j), 2^r*B.card ≤ Fintype.card (Slice V d j) ∧
      ∀ c ∉ B, ∀ h : ℕ,
        (var_offer X f k b base c (fun _ _ _ => True)).card ≤ d^j*h →
        (Bet.hits (fun c => var_offer X f k b base c (fun _ _ _ => True)) c).card ≤ 2*(h+r) :=
  Bet.high (var_predictable X f k b base _) (pow_pos hd _) r

end
end VFTEmulators.Length
