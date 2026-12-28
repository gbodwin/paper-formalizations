import RestorableShortestPaths.CoreWindowProbability

/-!
# A bounded list of key-tagged messages

This local serializer has a total behavior even on a congestion failure.
It emits at most cap entries, one per physical round, in identifier order.
If the queue fits, lookup recovers every message including absent keys.
-/

namespace RestorableShortestPaths.Distributed.Truncated

universe u
variable {n m cap : Nat} {α : Type u} {f : Fin m → Option α} {i : Fin m}

def present (f : Fin m → Option α) := Finset.univ.filter fun i => (f i).isSome

@[simp] theorem mem_present : i ∈ present f ↔ (f i).isSome = true := by simp [present]

def entries (f : Fin m → Option α) (l : List (Fin m)) :=
  l.filterMap fun i => (f i).map (Prod.mk i)

theorem entries_length (f : Fin m → Option α) :
    (entries f (List.finRange m)).length = (present f).card := by
  have he : ((List.finRange m).filter fun i => (f i).isSome).toFinset = present f := by
    ext i
    simp
  rw [← he,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    entries,List.length_filterMap_eq_countP,List.countP_eq_length_filter]
  simp

theorem lookup_entries (f : Fin m → Option α) (l : List (Fin m)) (i : Fin m) :
    (entries f l).lookup i = if i ∈ l then f i else none := by
  induction l with
  | nil => simp [entries]
  | cons j l ih =>
    by_cases he : i = j
    · subst j
      cases hh : f i with
      | none =>
        have hi : (entries f l).lookup i = none := by simp [ih,hh]
        simpa [entries,List.filterMap,hh] using hi
      | some a => simp [entries,List.filterMap,hh]
    · cases hh : f j <;> simpa [entries,List.filterMap,hh,he,List.lookup_cons,beq_eq_false_iff_ne.mpr he] using ih

def batch (cap : Nat) (f : Fin m → Option α) :=
  (entries f (List.finRange m)).take cap

theorem batch_bound (cap : Nat) (f : Fin m → Option α) : (batch cap f).length ≤ cap :=
  List.length_take_le ..

theorem batch_lookup (h : (present f).card ≤ cap) (i : Fin m) :
    (batch cap f).lookup i = f i := by
  rw [batch,List.take_of_length_le (by rwa [entries_length]),lookup_entries,
    ite_eq_left (List.mem_finRange _)]

end RestorableShortestPaths.Distributed.Truncated
