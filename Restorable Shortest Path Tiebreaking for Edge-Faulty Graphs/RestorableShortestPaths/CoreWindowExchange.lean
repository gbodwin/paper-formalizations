import RestorableShortestPaths.CoreWindowLocal

/-!
# Exchanging records and computing lower-fault ancestors locally

Base records can be sent once per source. Subsequent ancestor packets
and replacement records are sent only for active one-fault keys. A
recipient can reconstruct the missing entries from the earlier base
exchange. Local ports suffice for every parent lookup.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n f bits L B H j cap σ : Nat} {s x y : Fin n} {e : Arc (Fin n)}
  {A : State n} {net : Inputs n} {S : Finset (Fin n)} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {U : Memory n (addresses₁ n)}

def baseTable (A : State n) (H : Nat) (x s : Fin n) := gather (row A s) H x

theorem ExactRows.table_count (h : ExactRows G ρ w S A) (x : Fin n) (H : Nat) :
    (present (baseTable A H x)).card ≤ S.card := by
  apply Finset.card_le_card
  intro s hs
  obtain ⟨_,hr⟩ := Option.isSome_iff_exists.mp (mem_present.mp hs)
  obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp hr
  exact h.source hb

def shrink (H : Nat) (r : Record n) : Record n := ⟨r.val,tail H r.trail⟩

theorem ExactRows.shrink_base (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hl : L ≤ H) (x s : Fin n) :
    (baseTable A H x s).map (shrink L) = baseTable A L x s := by
  cases hh : row A s x with
  | none => simp [baseTable,gather,hh]
  | some a =>
    have hb := h.base (h.source hh)
    have hj := hb.valid hh
    rw [baseTable,baseTable,hb.ok.gather hg _ hj,hb.ok.gather hg _ hj]
    simp [shrink,record,tail_tail _ hl]

def sparse {α : Type} (A : State n) (L B : Nat) (x : Fin n)
    (F : Fin n → Arc (Fin n) → Option α) (i : Fin (addresses₁ n)) : Option α :=
  let z := (id₁ n).symm i
  if (offset (one z.2) (data₀ (row A z.1) L B) L B x).isSome then F z.1 z.2 else none

theorem sparse_count {α : Type} (F : Fin n → Arc (Fin n) → Option α)
    (h : ExactRows G ρ w S A) (hg : Generated G w (ρ [])) (hs : S.card ≤ σ)
    (x : Fin n) (L B : Nat) :
    (present (sparse A L B x F)).card ≤ capacity₁ σ L B := by
  apply Nat.le_trans _ ((h.single_count (net := fun _ => []) (bits := 0)
    (L := L) (B := B) hg x).trans (Nat.mul_le_mul_right _ hs))
  apply Finset.card_le_card
  intro i hi
  obtain ⟨⟨s,e⟩,rfl⟩ := (id₁ n).surjective i
  rw [participants,mem_present,singles_id]
  have hh := mem_present.mp hi
  simp only [sparse,Equiv.symm_apply_apply] at hh
  split at hh
  · assumption
  · contradiction

def relay (A : State n) (U : Memory n (addresses₁ n)) (L B H j : Nat) (x : Fin n) :=
  sparse A L B x (fun s e => (plan₁ A U s e L B H).send j x)

def records (A : State n) (U : Memory n (addresses₁ n)) (H B : Nat) (x : Fin n) :=
  sparse A H B x (fun s e => intermediate A U s H B x [e])

theorem plan_nil {P : Plan n} (h : P.parent x = none) :
    P.send j x = (P.fallback x).reverse[j]? := by
  cases j <;> rw [Plan.send,h]

theorem ExactRows.relay_read (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hs : S.card ≤ σ) (s x : Fin n) (e : Arc (Fin n)) (L B H j : Nat) :
    (if (offset (one e) (data₀ (row A s) L B) L B x).isSome then
       (batch (capacity₁ σ L B) (relay A U L B H j x)).lookup (id₁ n (s,e))
     else ((basePlan (row A s)).collect H x).reverse[j]?) =
       (plan₁ A U s e L B H).send j x := by
  unfold relay
  rw [batch_lookup (sparse_count _ h hg hs _ _ _)]
  simp only [sparse,Equiv.symm_apply_apply]
  split
  · rfl
  · rename_i hn
    exact (plan_nil (P := plan₁ A U s e L B H) (by simp [plan₁,hn])).symm

theorem ExactRows.records_read (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hs : S.card ≤ σ) (s x : Fin n) (e : Arc (Fin n)) (H B : Nat) :
    (if tested (row A s) H e x then
       (batch (capacity₁ σ H B) (records A U H B x)).lookup (id₁ n (s,e))
     else baseTable A H x s) = intermediate A U s H B x [e] := by
  unfold records
  rw [batch_lookup (sparse_count _ h hg hs _ _ _)]
  simp only [sparse,Equiv.symm_apply_apply]
  split
  · rename_i ht
    obtain ⟨_,hr⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨_,hb,_⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,hm,_⟩ := Option.map_eq_some_iff.mp hb
    have hbase := h.base (h.source hm)
    obtain ⟨hj,hh⟩ := (hbase.tested_iff hg).mp ht
    have hq : (query (data₀ (row A s) H B) x (width H B) (one e).first).isSome = true :=
      ((hbase.accurate hg e H B).query_iff (one e).first_mem (by unfold stored;omega)).mpr
        ⟨by rw [data₀,hbase.ok.gather hg _ hj];rfl,hh.grow (by unfold width;omega)⟩
    have hn : allNear (one e) (data₀ (row A s) H B) x (width H B) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      obtain rfl : c = (one e).first := List.mem_singleton.mp hc
      exact hq
    rw [offset,ite_eq_left hn,ite_eq_left hq]
  · rename_i ht
    rw [intermediate,ite_eq_right ht]
    rfl

end RestorableShortestPaths.Distributed.Truncated
