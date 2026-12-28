import RestorableShortestPaths.ExternalNames
namespace CheckedStartup
open RestorableShortestPaths Distributed Local Discovery Preorder
variable {n H w D : Nat} {G : Graph (Fin n)} {P : Neighbors n} {ids : Fin n → Nat} {o : Fin n}

def ascend (childrenAt : Fin n → List (Fin n)) (mark : Fin n → Bool) : Nat → Fin n → Nat
 | 0,v => (mark v).toNat
 | t+1,v => (mark v).toNat +
    ((childrenAt v).map fun u => unpack (num (ascend childrenAt mark t u))).sum

theorem tally (T : Preorder.Tree (Fin n)) (mark : Fin n → Bool) (t : Nat) :
    ascend T.kids mark t = fun v => ((Preorder.order T t v).filter mark).length := by
  induction t with
  | zero =>
    funext v
    cases h : mark v <;> simp [ascend,Preorder.order,h]
  | succ t ih =>
    funext v
    cases h : mark v <;>
      simp [ascend,Preorder.order,ih,unpack_num,List.filter_flatMap,List.length_flatMap,
        h,Nat.add_comm]

theorem up_bound (T : Preorder.Tree (Fin n)) (mark : Fin n → Bool) (t : Nat) (v : Fin n) :
    ascend T.kids mark t v ≤ n := by
  rw [tally]
  apply (List.length_filter_le ..).trans
  simpa only [size_eq] using size_short T t v

theorem down_bound (T : Preorder.Tree (Fin n)) (mark : Fin n → Bool) (H t : Nat) (v : Fin n) :
    Preorder.spread T.parent (ascend T.kids mark H) t v ≤ n := by
  induction t generalizing v with
  | zero =>
    simp only [Preorder.spread]
    split
    · exact up_bound ..
    · exact Nat.zero_le _
  | succ t ih =>
    cases h : T.parent v with
    | none => simp only [Preorder.spread,h];exact up_bound ..
    | some u => simpa only [Preorder.spread,h,unpack_num] using ih u

def count (P : Neighbors n) (ids : Fin n → Nat) (leader H : Nat)
    (mark : Fin n → Bool) (v : Fin n) :=
  let par := parentPort P (level P ids leader H)
  Preorder.spread par (ascend (children P par) mark H) H v

theorem exact_count (hp : Input G P) (hi : Function.Injective ids) (reach : Within G o H)
    (S : Finset (Fin n)) (v : Fin n) :
    count P ids (ids o) H (fun u => decide (u ∈ S)) v = S.card := by
  let T := build hp hi reach
  let mark := fun u => decide (u ∈ S)
  have h : ∀ u, T.depth u ≤ H := levels_bounded hp hi reach
  rw [count,parentPort_eq]
  change Preorder.spread T.parent (ascend T.kids mark H) H v = _
  rw [spread_eq T _ _ _ (h v),tally]
  have he : ((Preorder.order T H T.root).filter mark).toFinset = S := by
    ext u
    simp [listed T H u (h u),mark]
  exact (List.toFinset_card_of_nodup ((unique_order T H T.root).filter _)).symm.trans
    (congrArg Finset.card he)

theorem startup (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n)
    (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w) :
    ∃ i o, Elected G P ids D w i o ∧ expense i+postElection (2^i)+2*2^i ≤ 28*D+3 ∧
      (∀ (S : Finset (Fin n)) v, count P ids (flood P ids (2^i) v) (2^i)
        (fun u => decide (u ∈ S)) v = S.card) ∧
      (∀ (mark : Fin n → Bool) t v,
        let par := parentPort P (level P ids (ids o) (2^i))
        let totals := ascend (children P par) mark
        (num (totals t v)).length ≤ n.log2+2 ∧
        (num (Preorder.spread par (totals (2^i)) t v)).length ≤ n.log2+2) := by
  obtain ⟨i,o,he,hr,_⟩ := normalize hp hc hd hn hi hw hw'
  refine ⟨i,o,he,by have := he.size; omega,?_,?_⟩
  · intro S v
    rw [he.chosen]
    exact exact_count hp hi he.reached S v
  · intro mark t v
    rw [parentPort_eq]
    let T := build hp hi he.reached
    exact ⟨word_bits (up_bound T mark t v),word_bits (down_bound T mark (2^i) t v)⟩

#print axioms startup
end CheckedStartup
