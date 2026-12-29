import KeyOrdered
namespace GraphRegularity.Gate.Blocks.Sum
open Machine Addr Occ.Word
variable {k w n b : ℕ}
def load := (Cmd.bump ⋉ .add .i .ptr) ⋉ .load
def program := Addr.total .i .load load ⋉ .save
def price (k w : ℕ) := 1+addCost k+1+readTime w (1+k)+1
def cost (n k b : ℕ) :=
  let w := resWidth n b
  sumTime k (readTime w 0) (price k w)+saveTime w (residualOps n)+1
def list (f : Fin k → ℚ) := 0 :: (List.finRange k).map f
def input (w : ℕ) (f : Fin k → ℚ) : Env := ⟨table w (list f),[],[]⟩

theorem get (f : Fin k → ℚ) (i : Fin k) :
    Builds (put (fresh k) .i i.val) (input w f) w load (price k w) (.lit (f i)) := by
  let r := put (fresh k) .i i.val
  have m := (bump r).seq (plus r .i (by decide))
  rw [show r .i = i.val by simp [r,put]] at m
  have g : 1+i.val < (list f).length := by simp [list,Nat.add_comm]
  have p := literal (e := input w f) (r := r) (w := w) (by simp [r,put,fresh]) (xs := list f) rfl m g
  rw [show (list f)[1+i.val] = f i by simp [list,Nat.add_comm]] at p
  apply p.mono
  unfold price addCost readTime readCost
  gcongr <;> omega

theorem execute (f : Fin k → ℚ) (h : WL.Sized b f) (hk : k ≤ residualOps n) :
    let w := resWidth n b
    Runs program (cost n k b) (fresh k) (input w f) [] (fresh k)
      (store (input w f) (record w (∑ i, f i))) [] := by
  intro w
  have z : Builds (fresh k) (input w f) w .load (readTime w 0) (.lit 0) := by
    intro s
    have u := Addr.loadT (fresh k) (input w f) s (w := w) (i := 0) rfl (l := list f) rfl
      (by simp [list])
    rw [show put (fresh k) .ptr 0 = fresh k from Function.update_eq_self _ _] at u
    exact u
  have x := totalT .i (r := fresh k) rfl (by decide) rfl z (fun i => .lit (f i)) (get f)
  have v := collectBudget (b := b) (k := 0) (fun i => Expr.lit (f i))
    (fun i => ⟨h i,le_rfl⟩)
  have t := commit (b := b) (K := residualOps n) x v.1 (v.2.trans (by simpa using hk))
  rw [collected] at t
  exact t
end GraphRegularity.Gate.Blocks.Sum
