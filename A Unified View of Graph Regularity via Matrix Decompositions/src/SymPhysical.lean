import SymValue
import SymEmit
import PackUnique
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
open Algorithmic
def safe {I : Type} (w : ℕ) (f : I → ℚ) := ∀ i, Fits w (rep (f i))
def fitted (w : ℕ) (A : MatrixQ n) (D : Machine.Record n) :=
  safe w D.weights ∧ safe w (fun i => D.t.coef i/2) ∧ safe w A ∧
    safe w (result D.t) ∧ safe w (leftover A D)
theorem safeOf {I : Type} {f : I → ℚ} (h : WL.Sized b f) (n : ℕ) : safe (precision n b) f :=
  fun i => fits_bits ((h i).mono (Nat.le_add_left _ _))
theorem safeAll (h : WL.Sized k A) {D : Machine.Record n} (hd : Room k D) (κ : ℕ) :
    fitted (wd n k κ) A D := by
  let b := bits n k κ
  have f : WL.Sized b (result D.t) :=
    (bounded D.t hd.2.2 (all D.len)).mono (space (by simpa [all] using Nat.mul_le_mul_left 2 hd.1))
  have e := hd.2.1.mono (weightSpace n k κ)
  have a := h.mono (roomK n k κ)
  refine ⟨safeOf e n,safeOf (fun i => (halfBits (hd.2.2 i)).mono (coefSpace n k κ)) n,
    safeOf a n,safeOf f n,?_⟩
  intro p
  have l : Expr.Small b (entry A D.weights (result D.t) p) := ⟨a p,⟨e p.1,e p.2⟩,f p⟩
  have o : (entry A D.weights (result D.t) p).ops ≤ adjOps n :=
    show 3 ≤ adjOps n by unfold adjOps;omega
  exact fits_bits ((Expr.valBits l).mono (show Expr.width _ b ≤ Expr.width (adjOps n) b by
    unfold Expr.width;gcongr))
theorem numeric {x y : List ℚ} (hx : Level.Sized w x) (hy : Level.Sized w y)
    (he : table w x = table w y) : x = y := Pack.tableInj hx hy he
def rowAt (g : Grid) (n i : ℕ) (M : Cut (Fin n)) :=
  ∀ j : Fin n, At g (i*(n+1+(n+1))+j.val) (some (M.1 j)) ∧
    At g (i*(n+1+(n+1))+(n+1+j.val)) (some (M.2 j))
theorem align {r : ℕ} (f : Fin r → Cut (Fin n)) (i : Fin r) :
    rowAt ((List.finRange r).flatMap fun x => reply (f x)) n i.val (f i) := by
  intro j
  have m : At (List.finRange r) i.val i := by simp [At]
  constructor
  · apply At.flat (fun x => reply (f x)) m (fun _ => glen _)
    rw [fields,At,List.getElem?_append_left (by rw [sideLen];omega)]
    unfold side Occ.Stack.row
    rw [List.getElem?_append_left (by simp)]
    simp
  · apply At.flat (fun x => reply (f x)) m (fun _ => glen _)
    rw [fields,At,List.getElem?_append_right (by rw [sideLen];omega),sideLen,Nat.add_sub_cancel_left]
    unfold side Occ.Stack.row
    rw [List.getElem?_append_left (by simp)]
    simp
def halves (D : Machine.Record n) := (List.finRange D.len).map fun i => D.t.coef i/2
theorem codeHalf (D : Machine.Record n) (w : ℕ) :
    gh D.t w (List.finRange D.len) = table w (halves D) := by
  simp [gh,halves,table,List.flatMap_map]
theorem streamMeaning {D : Machine.Record n} (h : fitted w A D) :
    let s := streams D.t w
    Level.Sized w (halves D) ∧ s.2.1 = table w (halves D) ∧ s.2.2.2 = table w (halves D) ∧
    ∀ i : Fin D.len,
      rowAt s.1 n i.val (copyCut (Machine.output D) (true,i)) ∧
      rowAt s.2.2.1 n i.val (copyCut (Machine.output D) (false,i)) ∧
      ∀ u : Bool, ((halves D)[i.val]'(by simp [halves]):ℝ) = Algorithmic.half (Machine.output D) (u,i) := by
  intro s
  refine ⟨?_,codeHalf D w,codeHalf D w,fun i => ⟨align D.t.mask i,
    align (fun x => turned (D.t.mask x)) i,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h.2.1 i
  · intro u
    simp [halves,Algorithmic.half,Machine.output,pack]
end GraphRegularity.Gate.Trial.Symmetric
