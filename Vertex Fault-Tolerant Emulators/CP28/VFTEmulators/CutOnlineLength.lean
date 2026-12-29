import VFTEmulators.LightScan
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d j : ℕ}
variable (X : Input V) (f k b : ℕ) (base : PathCoins V d) (c : Slice V d j)

def cut_move := cut_step X f k (paths b k d (plug base c))
def cut_before (e : Sym2 V) := (X.past e).foldl (cut_move X f k b base c) ([],∅)
def cut_finalState := X.order.foldl (cut_move X f k b base c) ([],∅)
def cut_demand (e : Sym2 V) (F : Finset V) :=
  cutGate X (cut_before X f k b base c e).2 f k e F

def cut_offer (check : Sym2 V → V → V → Prop) :=
  univ.filter fun i : Idx V j =>
    i.1 ∈ X.G ∧ (∃ F, cut_demand X f k b base c i.1 F) ∧
    ∃ x y, x ≠ y ∧ completed b k ((cut_before X f k b base c i.1).1 ++ [i.1])
      i.1 i.2.toList x y ∧ check i.1 x y

theorem cut_actual (hk : 0 < k) :
    (cut_finalState X f k b base c).2 = cut_algorithm X f k b d (plug base c) ∧
    Emulator X.G (cut_finalState X f k b base c).2 (undirected X.W) (f/(2*k)) (2*k-1) :=
  ⟨rfl,cut_stretch _ _ _ _ _ hk _⟩

theorem cut_unaffected (i : Idx V j) (z : Fin (d^j)) (l : List (Sym2 V))
    (no : i.1 ∉ l) (a : State V) :
    l.foldl (cut_move X f k b base (Function.update c i z)) a =
    l.foldl (cut_move X f k b base c) a := by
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
    unfold cut_move cut_step paths
    dsimp only
    simp only [orient_eq,same]

theorem cut_predictable (check : Sym2 V → V → V → Prop) :
    Bet.Predict (fun i : Idx V j => X.rank i.1)
      (fun c => cut_offer X f k b base c check) := by
  intro c i u z le
  simp only [cut_offer,mem_filter,mem_univ,true_and]
  by_cases h : i.1 ∈ X.G
  · obtain ⟨_,_,_,_,lt,_⟩ := X.splitAt h
    have eq : cut_before X f k b base (Function.update c u z) i.1 =
        cut_before X f k b base c i.1 :=
      cut_unaffected X f k b base c u z _ (fun m => le.not_gt ((lt u.1).mpr m)) _
    simp only [cut_demand,eq]
  simp [h]

theorem cut_high (hd : 0 < d) (r : ℕ) :
    ∃ B : Finset (Slice V d j), 2^r*B.card ≤ Fintype.card (Slice V d j) ∧
      ∀ c ∉ B, ∀ h : ℕ,
        (cut_offer X f k b base c (fun _ _ _ => True)).card ≤ d^j*h →
        (Bet.hits (fun c => cut_offer X f k b base c (fun _ _ _ => True)) c).card ≤ 2*(h+r) :=
  Bet.high (cut_predictable X f k b base _) (pow_pos hd _) r

end
end VFTEmulators.Length
