import VFTEmulators.ShortRecord
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d j : ℕ}
abbrev Idx (V : Type) (j : ℕ) := Sym2 V × List.Vector V (j+2)
abbrev Slice (V : Type) (d j : ℕ) := Bet.Tape (Idx V j) (d^j)

variable (X : Input V) (f k b : ℕ) (base : PathCoins V d) (c : Slice V d j)

/-- j counts edges after the first one. Replace just this length of the tape. -/
def plug (base : PathCoins V d) (c : Slice V d j) : PathCoins V d :=
  fun e p => if h : p.length = j+2 then
    Fin.cast (by rw [h];simp) (c (e,⟨p,h⟩)) else base e p

def move := step X.G (undirected X.W) f (2*k-1) (paths b k d (plug base c))
def before (e : Sym2 V) := (X.past e).foldl (move X f k b base c) ([],∅)
def finalState := X.order.foldl (move X f k b base c) ([],∅)
def demand (e : Sym2 V) (F : Finset V) :=
  forces X.G (before X f k b base c e).2 (undirected X.W) f (2*k-1)
    (orientation e).1 (orientation e).2 F

def offer (check : Sym2 V → V → V → Prop) :=
  univ.filter fun i : Idx V j =>
    i.1 ∈ X.G ∧ (∃ F, demand X f k b base c i.1 F) ∧
    ∃ x y, x ≠ y ∧ completed b k ((before X f k b base c i.1).1 ++ [i.1])
      i.1 i.2.toList x y ∧ check i.1 x y

theorem actual (hk : 0 < k) :
    (finalState X f k b base c).2 = algorithm2 X.G X.W f k b d (plug base c) ∧
    Emulator X.G (finalState X f k b base c).2 (undirected X.W) f (2*k-1) :=
  ⟨rfl,lemma_3_1 _ _ _ _ _ _ hk _⟩

theorem unaffected (i : Idx V j) (z : Fin (d^j)) (l : List (Sym2 V))
    (no : i.1 ∉ l) (a : State V) :
    l.foldl (move X f k b base (Function.update c i z)) a =
    l.foldl (move X f k b base c) a := by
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
    unfold move step paths
    dsimp only
    simp only [orient_eq,same]

theorem predictable (check : Sym2 V → V → V → Prop) :
    Bet.Predict (fun i : Idx V j => X.rank i.1)
      (fun c => offer X f k b base c check) := by
  intro c i u z le
  simp only [offer,mem_filter,mem_univ,true_and]
  by_cases h : i.1 ∈ X.G
  · obtain ⟨_,_,_,_,lt,_⟩ := X.splitAt h
    have eq : before X f k b base (Function.update c u z) i.1 =
        before X f k b base c i.1 :=
      unaffected X f k b base c u z _ (fun m => le.not_gt ((lt u.1).mpr m)) _
    simp only [demand,eq]
  simp [h]

theorem high (hd : 0 < d) (r : ℕ) :
    ∃ B : Finset (Slice V d j), 2^r*B.card ≤ Fintype.card (Slice V d j) ∧
      ∀ c ∉ B, ∀ h : ℕ,
        (offer X f k b base c (fun _ _ _ => True)).card ≤ d^j*h →
        (Bet.hits (fun c => offer X f k b base c (fun _ _ _ => True)) c).card ≤ 2*(h+r) :=
  Bet.high (predictable X f k b base _) (pow_pos hd _) r

end
end VFTEmulators.Length
