import VFTEmulators.CutAlgorithmTwo
namespace VFTEmulators.Inter
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k f b d : ℕ}
local notation "N" => Fintype.card V

def prefixTest (X : Input V) (f k b d : ℕ) (coins : PathCoins V d)
    (a : State V) (e : Sym2 V) : State V :=
  let x := (orientation e).1
  let y := (orientation e).2
  if (Finder.capped (light X e) a.2 x y k f).1 then
    let h := a.1 ++ [e]
    (h,insert e a.2 ∪ paths b k d coins h x y ∅)
  else a

def prefixOnline (X : Input V) (f k b d : ℕ) (coins : PathCoins V d) :=
  (X.order.foldl (prefixTest X f k b d coins) ([],∅)).2

theorem prefix_eq (X : Input V) (pk : 0 < k) (coins : PathCoins V d) :
    prefixOnline X f k b d coins = cut_algorithm X (2*k*f) k b d coins := by
  have le : 0 < 2*k := by positivity
  have aux (l : List (Sym2 V)) (inside : ∀ e ∈ l, e ∈ X.G) (a : State V) :
      l.foldl (prefixTest X f k b d coins) a =
      l.foldl (cut_step X (2*k*f) k (paths b k d coins)) a := by
    induction l generalizing a with
    | nil => rfl
    | cons e l ih =>
      have he := inside e (by simp)
      rw [← orient_eq e] at he
      have ans := cutGate_iff (X := X) (H := a.2) (e := e) (f := 2*k*f) (k := k)
        (X.simple _ _ he)
      rw [Nat.mul_div_cancel_left _ le] at ans
      rw [List.foldl_cons,List.foldl_cons,ih (fun u m => inside u (List.mem_cons_of_mem _ m))]
      congr 1
      unfold prefixTest cut_step
      dsimp only
      split
      · rename_i yes
        rw [dite_eq_left (ans.mpr yes)]
        rfl
      rename_i no
      rw [dite_eq_right (mt ans.mp no)]
  exact congrArg Prod.snd (aux X.order (fun e => ((ordered X.G X.W).2.2 e).mp) _)

theorem section_four (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let g := 2*k*f
    let d := choice N g k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => prefixOnline X f k (32*k*d) d
      (full (positiveChoice N pk (show 0 < g by unfold g;positivity)) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (output t).card ≤ cap N k d ∧ Rate N g k (output t).card := by
  have h := cut_algorithm2_rate X (show 0 < 2*k*f by positivity) pk hk
  dsimp only at h ⊢
  rw [Nat.mul_div_cancel_left _ (show 0 < 2*k by positivity)] at h
  simp only [prefix_eq X pk]
  exact h
end
end VFTEmulators.Inter
