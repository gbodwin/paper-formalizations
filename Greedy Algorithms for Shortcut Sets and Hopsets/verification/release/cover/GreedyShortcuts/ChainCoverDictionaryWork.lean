import Std.Data.TreeMap.Lemmas
import Mathlib.Data.Nat.Size

/-! Source-level dictionary search counts for sparse cover preparation. -/
namespace GreedyShortcuts.ChainCoverFlow.DictionaryWork

open Std.DTreeMap.Internal

variable {α : Type*} {β : α → Type*}

def height : Impl α β → ℕ
  | .leaf => 0
  | .inner _ _ _ l r => max (height l) (height r) + 1

private theorem child_weight (l r : ℕ) (h : Impl.BalancedAtRoot l r) :
    4 * (l + 1) ≤ 3 * (l + 1 + r + 1) ∧ 4 * (r + 1) ≤ 3 * (l + 1 + r + 1) := by
  simp only [Impl.BalancedAtRoot, delta] at h
  rcases h with h | h <;> omega

private theorem next_level {h n w : ℕ} (hchild : 4 ^ h ≤ w * 3 ^ h)
    (hweight : 4 * w ≤ 3 * n) : 4 ^ (h + 1) ≤ n * 3 ^ (h + 1) := by
  calc
    _ = 4 ^ h * 4 := Nat.pow_succ _ _
    _ ≤ w * 3 ^ h * 4 := Nat.mul_le_mul_right _ hchild
    _ = (4 * w) * 3 ^ h := by ac_rfl
    _ ≤ (3 * n) * 3 ^ h := Nat.mul_le_mul_right _ hweight
    _ = n * 3 ^ (h + 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem height_weight {tree : Impl α β} (hb : tree.Balanced) :
    4 ^ height tree ≤ (tree.size + 1) * 3 ^ height tree := by
  induction hb with
  | leaf => simp [height, Impl.size_leaf]
  | @inner sz k v l r hbl hbr hr hs il ir =>
    have ⟨hl,hr⟩ := child_weight l.size r.size hr
    rw [height]
    change 4 ^ (max (height l) (height r) + 1) ≤
      (sz + 1) * 3 ^ (max (height l) (height r) + 1)
    rw [hs]
    rcases Nat.le_total (height l) (height r) with h | h
    · rw [Nat.max_eq_right h]
      exact next_level ir hr
    · rw [Nat.max_eq_left h]
      exact next_level il hl

private theorem factor_after_three_levels (q r : ℕ) :
    2 ^ q * 3 ^ (3 * q + r) ≤ 4 ^ (3 * q + r) := by
  simp only [Nat.pow_add,Nat.pow_mul]
  calc
    _ = (2 * 3 ^ 3) ^ q * 3 ^ r := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (4 ^ 3) ^ q * 4 ^ r := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) q)
      (Nat.pow_le_pow_left (by decide) r)

theorem height_le_logarithmic {tree : Impl α β} (h : tree.Balanced) :
    height tree ≤ 3 * Nat.log2 (tree.size + 1) + 2 := by
  let d := height tree
  have hmod : 3 * (d / 3) + d % 3 = d := Nat.div_add_mod d 3
  have hpow := factor_after_three_levels (d / 3) (d % 3)
  rw [hmod] at hpow
  have hweight : 4 ^ d ≤ (tree.size + 1) * 3 ^ d := height_weight h
  have hsize : 2 ^ (d / 3) ≤ tree.size + 1 :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hpow hweight) (Nat.pow_pos (by decide))
  have hlog : d / 3 ≤ Nat.log2 (tree.size + 1) :=
    (Nat.le_log2 (Nat.succ_ne_zero tree.size)).2 hsize
  change d ≤ _
  omega

variable {δ : Type*} [Ord α]

/-- One dispatch per node visited by the literal constant-valued lookup. -/
def lookupCounted (t : Impl α (fun _ => δ)) (k : α) : Option δ × ℕ :=
  match t with
  | .leaf => (none, 1)
  | .inner _ k' v l r =>
    match compare k k' with
    | .lt => let (out, work) := lookupCounted l k; (out, work + 1)
    | .gt => let (out, work) := lookupCounted r k; (out, work + 1)
    | .eq => (some v, 1)

theorem lookupCounted_spec (t : Impl α (fun _ => δ)) (k : α) :
    (lookupCounted t k).1 = Impl.Const.get? t k ∧ (lookupCounted t k).2 ≤ height t + 1 := by
  induction t with
  | leaf => simp [lookupCounted,Impl.Const.get?,height]
  | inner sz key val l r il ir =>
    cases hc : compare k key with
    | lt =>
      refine ⟨by simp [lookupCounted,Impl.Const.get?,hc,il.1],?_⟩
      simp only [lookupCounted,hc,height]
      have hmax := Nat.le_max_left (height l) (height r)
      have hi := il.2
      omega
    | gt =>
      refine ⟨by simp [lookupCounted,Impl.Const.get?,hc,ir.1],?_⟩
      simp only [lookupCounted,hc,height]
      have hmax := Nat.le_max_right (height l) (height r)
      have hi := ir.2
      omega
    | eq => simp [lookupCounted,Impl.Const.get?,hc,height]

theorem lookupCounted_logarithmic {t : Impl α (fun _ => δ)} (hb : t.Balanced) (k : α) :
    (lookupCounted t k).1 = Impl.Const.get? t k ∧
      (lookupCounted t k).2 ≤ 3 * Nat.log2 (t.size + 1) + 3 :=
  ⟨(lookupCounted_spec t k).1,
    Nat.le_trans (lookupCounted_spec t k).2 (Nat.add_le_add_right (height_le_logarithmic hb) 1)⟩

/-- Mirror the single descending insertion call and charge one local
dispatch on its return, including the bounded rotation at that level. -/
def insertCounted (t : Impl α β) (k : α) (v : β k) : Impl α β × ℕ :=
  match t with
  | .leaf => (.inner 1 k v .leaf .leaf, 1)
  | .inner sz key val l r =>
    match compare k key with
    | .lt =>
      let (left, work) := insertCounted l k v
      (Impl.balanceL! key val left r, work + 1)
    | .gt =>
      let (right, work) := insertCounted r k v
      (Impl.balanceR! key val l right, work + 1)
    | .eq => (.inner sz k v l r, 1)

theorem insertCounted_spec (t : Impl α β) (k : α) (v : β k) :
    (insertCounted t k v).1 = t.insert! k v ∧ (insertCounted t k v).2 ≤ height t + 1 := by
  induction t with
  | leaf => simp [insertCounted,Impl.insert!,height]
  | inner sz key val l r il ir =>
    cases hc : compare k key with
    | lt =>
      refine ⟨by simp [insertCounted,Impl.insert!,hc,il.1],?_⟩
      simp only [insertCounted,hc,height]
      have hmax := Nat.le_max_left (height l) (height r)
      have hi := il.2
      omega
    | gt =>
      refine ⟨by simp [insertCounted,Impl.insert!,hc,ir.1],?_⟩
      simp only [insertCounted,hc,height]
      have hmax := Nat.le_max_right (height l) (height r)
      have hi := ir.2
      omega
    | eq => simp [insertCounted,Impl.insert!,hc,height]

omit [Ord α] in
theorem treeMap_lookup {cmp : α → α → Ordering} (t : Std.TreeMap α δ cmp) (k : α) :
    letI : Ord α := ⟨cmp⟩
    (lookupCounted t.inner.inner k).1 = t.get? k ∧
      (lookupCounted t.inner.inner k).2 ≤ 3 * Nat.log2 (t.size + 1) + 3 := by
  let : Ord α := ⟨cmp⟩
  exact lookupCounted_logarithmic t.inner.wf.balanced k

omit [Ord α] in
theorem treeMap_insert {cmp : α → α → Ordering} (t : Std.TreeMap α δ cmp) (k : α) (v : δ) :
    letI : Ord α := ⟨cmp⟩
    (insertCounted t.inner.inner k v).1 = (t.insert k v).inner.inner ∧
      (insertCounted t.inner.inner k v).2 ≤ 3 * Nat.log2 (t.size + 1) + 3 := by
  let : Ord α := ⟨cmp⟩
  have hs := insertCounted_spec t.inner.inner k v
  refine ⟨?_,Nat.le_trans hs.2
    (Nat.add_le_add_right (height_le_logarithmic t.inner.wf.balanced) 1)⟩
  change (insertCounted t.inner.inner k v).1 = (t.inner.inner.insert k v t.inner.wf.balanced).impl
  exact hs.1.trans (Impl.insert_eq_insert! (h := t.inner.wf.balanced)).symm

omit [Ord α] in
/-- Reuse the certified counted result as a bundled dictionary. The
correspondence proof supplies well-formedness without a second insertion. -/
def mapInsertCounted {cmp : α → α → Ordering} (t : Std.TreeMap α δ cmp) (k : α) (v : δ) :
    Std.TreeMap α δ cmp × ℕ :=
  letI : Ord α := ⟨cmp⟩
  let counted := insertCounted t.inner.inner k v
  let next : Std.TreeMap α δ cmp := ⟨⟨counted.1, by
    have he : counted.1 = (t.insert k v).inner.inner := (treeMap_insert t k v).1
    rw [he]
    exact (t.insert k v).inner.wf⟩⟩
  (next, counted.2)

omit [Ord α] in
theorem mapInsertCounted_spec {cmp : α → α → Ordering} (t : Std.TreeMap α δ cmp) (k : α) (v : δ) :
    (mapInsertCounted t k v).1 = t.insert k v ∧
      (mapInsertCounted t k v).2 ≤ 3 * Nat.log2 (t.size + 1) + 3 := by
  have inj : Function.Injective (fun m : Std.TreeMap α δ cmp => m.inner.inner) := by
    rintro ⟨⟨a,ha⟩⟩ ⟨⟨b,hb⟩⟩ h
    cases h
    rfl
  exact ⟨inj (treeMap_insert t k v).1,(treeMap_insert t k v).2⟩

private theorem lookup_isSome_eq_contains (t : Impl α (fun _ => δ)) (k : α) :
    (Impl.Const.get? t k).isSome = t.contains k := by
  induction t with
  | leaf => rfl
  | inner sz key val l r il ir =>
    cases h : compare k key <;> simp [Impl.Const.get?,Impl.contains,h,il,ir]

/-- The set insertion first tests membership and only then inserts. -/
def insertIfNewCounted (t : Impl α (fun _ => δ)) (k : α) (v : δ) :
    Impl α (fun _ => δ) × ℕ :=
  let (hit, work) := lookupCounted t k
  if hit.isSome then (t, work)
  else
    let (out, more) := insertCounted t k v
    (out, work + more)

theorem insertIfNewCounted_spec (t : Impl α (fun _ => δ)) (hb : t.Balanced) (k : α) (v : δ) :
    (insertIfNewCounted t k v).1 = (t.insertIfNew k v hb).impl ∧
      (insertIfNewCounted t k v).2 ≤ 2 * (3 * Nat.log2 (t.size + 1) + 3) := by
  have hlook := lookupCounted_logarithmic hb k
  have hins := insertCounted_spec t k v
  have hbound := height_le_logarithmic hb
  have hhit : (lookupCounted t k).1.isSome = t.contains k := by
    rw [hlook.1,lookup_isSome_eq_contains]
  rw [Impl.insertIfNew_eq_insertIfNew!,Impl.insertIfNew!,insertIfNewCounted]
  simp only [hhit]
  split
  · exact ⟨rfl,by omega⟩
  · exact ⟨hins.1,by omega⟩

end GreedyShortcuts.ChainCoverFlow.DictionaryWork
