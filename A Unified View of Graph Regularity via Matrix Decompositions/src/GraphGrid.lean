import GraphEmit
namespace GraphRegularity.Gate.GraphOut.Grid
open Addr
open Occ.Stack
def finish (n : ℕ) (m : Store) (g : Addr.Grid) := Addr.State.exec (start n .active m g)
def advanceG : Addr.State → Option Addr.State
  | .drain n m [] [] g => some (finish n m g)
  | .exec _ => none
  | s => Addr.tick s
theorem follow {α : Type} (f : α → α) (inj : α → Addr.State)
    (single : ∀ t, f t ≠ t → advanceG (inj t) = some (inj (f t))) (k : ℕ) (t : α) :
    Within advanceG k (inj t) (inj (f^[k] t)) := by
  induction k generalizing t with
  | zero => exact .exactT (.refl _)
  | succ k ih =>
    by_cases h : f t = t
    · rw [Function.iterate_fixed h]
      exact (Within.exactT (.refl _)).mono (Nat.zero_le _)
    rw [Function.iterate_succ_apply]
    exact .cons (single t h) (ih _)
theorem transpose (n : ℕ) (m : Store) (k : ℕ) (s : Tr.Config) :
    Within advanceG k (.split n m s) (.split n m (Tr.move^[k] s)) := by
  apply follow Tr.move (.split n m)
  rintro ⟨pc,i,r,o⟩ h
  cases pc <;> first | rfl | exact False.elim (h rfl)
theorem compareCols (n : ℕ) (m : Store) (g : Addr.Grid) (k : ℕ) (s : Tag.Config) :
    Within advanceG k (.matchCols n m g s) (.matchCols n m g (Tag.move^[k] s)) := by
  apply follow Tag.move (.matchCols n m g)
  rintro ⟨pc,p,c,r,t,o⟩ h
  cases pc <;> first | rfl | exact False.elim (h rfl)
theorem drainT (n : ℕ) (m : Store) (g ref mask : Addr.Grid) :
    Trace advanceG (g.length+(ref.length+1)) (.drain n m g ref mask) (finish n m mask) := by
  induction g with
  | cons x g ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
  | nil =>
    rw [List.length_nil,zero_add]
    induction ref with
    | nil => exact .cons rfl (.refl _)
    | cons x ref ih => exact .cons rfl ih

theorem gridT {n : ℕ} [NeZero n] (m : Store) (P : Occ.Part (Fin n)) :
    Within advanceG (gridTime n) (initial n m (encodePart P)) (finish n m (eqGrid P)) := by
  let fs := prior P
  let sig := Tr.signature fs
  let g := Tr.packed fs []
  let ref := tape (Tag.encode sig)
  have k : fs.length ≤ n := by rw [show fs = prior P from rfl,priorLength]; simpa using P.size
  have ne : fs ≠ [] := by
    intro h
    have u := priorLength P
    rw [show prior P = [] from h,List.length_nil] at u
    have v := (P.f 0).isLt
    omega
  have a := transpose n m (Tr.ticks fs.length n)
    ⟨.next,Tr.packed fs (List.finRange n),[],[]⟩
  have q := Tr.execute fs ne (List.finRange n) []
  rw [List.length_finRange,List.append_nil] at q
  rw [q] at a
  have hw : ∀ i, (sig i).length = fs.length := by simp [sig,Tr.signature]
  have b := compareCols n m g (Tag.total n fs.length) (Tag.beginOn ref.reverse)
  have d : Tag.matching sig = fun p : Fin n × Fin n => decide (P.f p.1 = P.f p.2) := by
    funext p
    simp only [Tag.matching,sig,Tr.signature,List.map_inj_left,fs,priorEq]
  have v := Tag.matrix sig fs.length hw
  rw [d] at v
  rw [show ref = tape (Tag.encode sig) from rfl,v] at b
  have c := drainT n m g ref (eqGrid P)
  have gl : g.length = fs.length := by simp [g,Tr.packedLen]
  have rl : ref.length = n*(fs.length+1) := by
    unfold ref
    rw [Tag.tape_len fs.length _ (by simp [Tag.encode,hw])]
    simp [Tag.encode]
  rw [gl,rl] at c
  rw [priorCode]
  have h : Within advanceG (Tr.ticks fs.length n+
      (Tag.total n fs.length+(fs.length+(n*(fs.length+1)+1)+1)+1))
      (initial n m (Tr.packed fs (List.finRange n))) (finish n m (eqGrid P)) :=
    a.trans (.cons rfl (b.trans (.cons rfl (.exactT c))))
  apply h.mono
  apply Nat.add_le_add ((Tr.budget _ _).trans ?_) ?_
  · unfold Tr.per; gcongr
  · unfold Tag.total Tag.cost; gcongr
end GraphRegularity.Gate.GraphOut.Grid
