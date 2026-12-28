import RestorableShortestPaths.NameTree
import RestorableShortestPaths.CoreCensus

/-! # Exchanging subtree sizes, population and new names on physical ports

The computation consumes just port lists, the numeric leader and the
successful radius. Indexed arrays in the semantics represent the states of
different processors. In an upward round each child sends its own count.
In a downward round a parent sends the prefix sum appropriate to that port.
-/

namespace RestorableShortestPaths.Distributed.Preorder

open Local Discovery
variable {n H : Nat} {G : Graph (Fin n)} {P : Neighbors n} {o : Fin n} {ids : Fin n → Nat}

def parentPort (P : Neighbors n) (h : Fin n → Nat) (v : Fin n) :=
  (P v).find? (fun u => decide (unpack (num (h u))+1=h v))

theorem parentPort_eq (P : Neighbors n) (h : Fin n → Nat) : parentPort P h = choose P h := by
  funext v;simp [parentPort,choose,unpack_num]

def upward (kids : Fin n → List (Fin n)) : Nat → Fin n → Nat
  | 0,_ => 1
  | t+1,v => 1+((kids v).map (fun u => unpack (num (upward kids t u)))).sum

theorem up_eq (T : Tree (Fin n)) (t : Nat) : upward T.kids t = size T t := by
  induction t with
  | zero => rfl
  | succ t ih => funext v;simp [upward,size,ih,unpack_num]

def downward (h : Fin n → Nat) (par : Fin n → Option (Fin n)) (kids : Fin n → List (Fin n))
    (H : Nat) : Nat → Fin n → Nat
  | 0,_ => 0
  | t+1,v => match par v with
    | none => 0
    | some u =>
      let sizes := fun y => unpack (num (upward kids (H-(h u+1)) y))
      unpack (num (downward h par kids H t u+1+before sizes v (kids u)))

theorem down_eq (T : Tree (Fin n)) (H t : Nat) :
    downward T.depth T.parent T.kids H t = offset T H t := by
  induction t with
  | zero => rfl
  | succ t ih => funext v;cases he : T.parent v <;> simp [downward,offset,he,ih,up_eq,unpack_num]

def spread (par : Fin n → Option (Fin n)) (count : Fin n → Nat) : Nat → Fin n → Nat
  | 0,v => if (par v).isNone then count v else 0
  | t+1,v => match par v with
    | none => count v
    | some u => unpack (num (spread par count t u))

theorem spread_eq (T : Tree (Fin n)) (count : Fin n → Nat) (t : Nat) (v : Fin n)
    (hv : T.depth v ≤ t) : spread T.parent count t v = count T.root := by
  induction t generalizing v with
  | zero =>
    cases he : T.parent v with
    | none => simp only [spread,he,Option.isNone_none,ite_true]; exact congrArg count ((T.top v).mp he)
    | some u => have := T.step _ _ he;omega
  | succ t ih =>
    cases he : T.parent v with
    | none => simp only [spread,he]; exact congrArg count ((T.top v).mp he)
    | some u => have := T.step _ _ he;simp [spread,he,unpack_num,ih u (by omega)]

def localNames (P : Neighbors n) (ids : Fin n → Nat) (leader H : Nat) (v : Fin n) :
    Nat × Nat × List Nat :=
  let h := level P ids leader H
  let par := parentPort P h
  let kids := children P par
  let addr := downward h par kids H H
  (spread par (upward kids H) H v,addr v,(P v).map fun u => unpack (num (addr u)))

theorem names (hp : Input G P) (hi : Function.Injective ids) (range : Within G o H) :
    ∃ e : Fin n ≃ Fin n, ∀ v,
      localNames P ids (ids o) H v = (n,(e v).val,(P v).map (fun u => (e u).val)) := by
  let T := build hp hi range
  have bound : ∀ v, T.depth v ≤ H := levels_bounded hp hi range
  let E := Equiv.ofBijective (address T H bound) (address_bijective T H bound)
  let e := E.trans (finCongr (Fintype.card_fin n))
  refine ⟨e,fun v => ?_⟩
  simp only [localNames,parentPort_eq]
  change (spread T.parent (upward T.kids H) H v,downward T.depth T.parent T.kids H H v,
    (P v).map (fun u => unpack (num (downward T.depth T.parent T.kids H H u)))) = _
  simp only [spread_eq T _ _ _ (bound _),up_eq,down_eq,unpack_num,population T H bound,Fintype.card_fin]
  rfl

theorem size_short (T : Tree (Fin n)) (t : Nat) (v : Fin n) : size T t v ≤ n := by
  rw [size_eq]
  have he := (unique_order T t v)
  simpa [List.toFinset_card_of_nodup he] using (order T t v).toFinset.card_le_univ

theorem offset_mono (T : Tree (Fin n)) (H t : Nat) (v : Fin n) :
    offset T H t v ≤ offset T H (t+1) v := by
  induction t generalizing v with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    cases h : T.parent v with
    | none => simp [offset,h]
    | some u => simpa only [offset,h,Nat.add_le_add_iff_right] using (show offset T H (t+1) v ≤ offset T H (t+2) v by
        simp only [offset,h,Nat.add_le_add_iff_right]; exact ih u)

theorem offset_short (T : Tree (Fin n)) {H : Nat} (bound : ∀ v, T.depth v ≤ H) (t : Nat) (ht : t ≤ H) (v : Fin n) :
    offset T H t v < n := by
  have hm : Monotone (fun k => offset T H k v) := monotone_nat_of_le_succ (fun k => offset_mono T H k v)
  exact (hm ht).trans_lt (by simpa using offset_lt T bound v)

theorem population_short (T : Tree (Fin n)) (H t : Nat) (v : Fin n) :
    spread T.parent (upward T.kids H) t v ≤ n := by
  induction t generalizing v with
  | zero => unfold spread;split <;> simp [up_eq,size_short]
  | succ t ih =>
    cases h : T.parent v with
    | none => simp [spread,h,up_eq,size_short]
    | some u => simpa only [spread,h,unpack_num] using ih u

theorem word_bits {b x : Nat} (h : x ≤ b) : (num x).length ≤ b.log2+2 := by
  rw [num,Binary.vertex_width,Nat.log2_two_pow]
  have hx : x.log2 ≤ b.log2 := by
    by_cases hz : x=0
    · simp [hz]
    exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hz).trans h)
  omega

end RestorableShortestPaths.Distributed.Preorder

