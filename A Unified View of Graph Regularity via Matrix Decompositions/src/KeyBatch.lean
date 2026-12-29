import KeyBuild
namespace GraphRegularity.Gate.Key
open Addr Machine
variable {n r b D : ℕ} {d : DistQ n} {e : Env} {C : Fin r → Cut (Fin n)} {U X : Finset (Fin n)}
def bank (n r : ℕ) := put (fresh n) .q (r*2)
def sideLoop := Cmd.add .q .p ⋉ .loop .p (fieldCmd ⋉ .save)
def program := sideLoop ⋉ countCmd ⋉ .save
def unitTime (n r w : ℕ) := fieldCost n r w+saveTime w (K n)+1
def sideTime (n r w : ℕ) := addCost (r*2)+loopTime (r*2) (unitTime n r w)+1
def cost (n r b : ℕ) :=
  let w := width n b
  sideTime n r w+(countTime n w+saveTime w (K n)+1)+1
def columns (C : Fin r → Cut (Fin n)) (U X : Finset (Fin n)) (d : DistQ n) (D : ℕ) :=
  (indices r).map fun p => (fieldE C U X d D p).value

theorem sides [NeZero n] (h : Input b D d) (hm : e.mem = memory (width n b) (data d D))
    (hg : e.grid = grid C U X) :
    let w := width n b
    Runs sideLoop (sideTime n r w) (bank n r) e [] (bank n r)
      (store e (table w (columns C U X d D))) [] := by
  intro w
  let a := bank n r
  let xs := columns C U X d D
  have l : xs.length = r*2 := by simp [xs,columns]
  have ap : a .p = 0 := by simp [a,bank,fresh,put]
  have aq : a .q = r*2 := by simp [a,bank,put]
  have t := loopT a .p (a := fieldCmd ⋉ .save) (k := unitTime n r w) (r*2)
    (fun i => store e (table w (xs.drop i))) (fun _ => []) (by
      intro j hj
      have u := ((loopReady n).set .q (r*2) (.inr rfl)).set .p j (.inl rfl)
      have g : j < (indices r).length := by simpa using hj
      have f := fieldRun u (d := d) (D := D) (w := w)
        (e := store e (table w (xs.drop (j+1)))) hm hg j g (by simp [put])
      have v := fieldBound C h U X (indices r)[j]
      have z := commit f v.1 v.2
      have hj' : j < xs.length := by omega
      have y : xs[j] = (fieldE C U X d D (indices r)[j]).value := by simp [xs,columns]
      rw [← List.getElem_cons_drop hj',table_cons,y]
      simpa only [unitTime,store,List.append_assoc,w,width,a,bank] using z)
  have p := copyT a e [] .q .p (by decide)
  rw [aq,ap,zero_add] at p
  rw [List.drop_eq_nil_of_le l.le,List.drop_zero,
    show put a .p 0 = a by rw [← ap]; exact Function.update_eq_self _ _] at t
  exact p.seq t

theorem records [NeZero n] (h : Input b D d) (hm : e.mem = memory (width n b) (data d D))
    (hg : e.grid = grid C U X) :
    Runs program (cost n r b) (bank n r) e [] (bank n r)
      (store e (table (width n b) (vals C U X d D))) [] := by
  let w := width n b
  let out := table w (columns C U X d D)
  have a := countRun ((loopReady n).set .q (r*2) (.inr rfl))
    (w := w) (d := d) (D := D) (e := store e out) hm hg
  have k := countBound X b
  have z := (sides h hm hg).seq (commit a k.1 k.2)
  rw [vals,table_cons]
  unfold store
  rw [List.append_assoc]
  exact z
end GraphRegularity.Gate.Key
