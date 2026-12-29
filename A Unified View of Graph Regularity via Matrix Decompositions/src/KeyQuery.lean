import KeyCell
namespace GraphRegularity.Gate.Blocks
open Addr Machine Occ.Word
variable {n b : ℕ} {e : Env} {d : Data n} (P : Occ.Part (Fin n))
  (x : Fin P.k × Fin P.k)
def generate := each .i (each .j (inclusion ⋉ .save))
def queryTime (n b : ℕ) :=
  let w := resWidth n b
  eachTime n (eachTime n (testTime n (testTime n (cap n w)) + saveTime w (residualOps n)+1))
theorem query (h : WL.Sized b d.M) (hm : e.mem = memory (resWidth n b) d) (s : Rows)
    (hg : e.grid = reply (pair P x) ++ s) :
    Runs generate (queryTime n b) (fresh n) e [] (fresh n)
      (store e (mcode (resWidth n b) (localM P x d.M))) [] := by
  unfold generate queryTime mcode
  apply batch (n := n) (r := fresh n) .i rfl (by decide) rfl
  intro i t
  rw [vcode_eq]
  have a := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
  apply batch (n := n) (r := put (fresh n) .i i.val) .j (by simp [put,fresh])
    (by decide) (by simp [put,fresh])
  intro j u
  have c := a.set .j j.val (by decide) (by decide) (by decide)
  have z := cell P x c (e := store (store e t) u) (d := d) hm s hg i j
    ⟨by simp [put],by decide,by decide⟩ ⟨by simp [put],by decide,by decide⟩
  have v := commit (K := residualOps n) (b := b) z (small P x (d := d) h (i,j)) (Nat.zero_le _)
  exact v
end GraphRegularity.Gate.Blocks
