import LocalError.Tags

namespace LocalError.Network
open Scan Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {s t : V}
  {p : N.G.Walk s t} {u : Sym2 V → V} {α : ℚ}

def rows (l : List (Row (Sym2 V))) := (keys l).toFinset

omit [Fintype V] in
theorem rows_size {l : List (Row (Sym2 V))} (hn : (keys l).Nodup) :
    (rows l).card = l.length := by
  rw [rows,List.toFinset_card_of_nodup hn,keys,List.length_map]

omit [Fintype V] in
theorem row_mem {l : List (Row (Sym2 V))} {e : Sym2 V} :
    e ∈ rows l ↔ ∃ a ∈ l, a.key = e := by
  simp [rows,keys]

theorem screen_refines {l : List (Row (Sym2 V))} {a : Row (Sym2 V)}
    (ha : a ∈ l) (hs : N.Short p) (ht : ∀ r ∈ l, N.Tagged p u r) (α : ℚ) :
    rows (screen a.pos (2*α*a.cost) l).1 =
      rows l \ N.removed u α (rows l) a.key := by
  rw [(screen_spec ..).1]
  ext e
  rw [mem_sdiff,mem_removed,row_mem,row_mem]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨h,h'⟩ := List.mem_filter.mp hb
    exact ⟨⟨b,h,rfl⟩,fun hno => ((ht _ ha).test (ht _ h) hs α).mp (of_decide_eq_true h') hno.2⟩
  · rintro ⟨⟨b,hb,rfl⟩,hno⟩
    exact ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true
      (((ht _ ha).test (ht _ hb) hs α).mpr
        (fun h => hno ⟨⟨b,hb,rfl⟩,h⟩))⟩,rfl⟩

theorem scan_refines (hs : N.Short p) (hα : 0 ≤ α) (fuel : ℕ) (l : List (Row (Sym2 V)))
    (hlen : l.length ≤ fuel) (hn : (keys l).Nodup) (ht : ∀ r ∈ l, N.Tagged p u r) :
    let o := loop α fuel l
    N.Delete u α (rows l) o.chosen.toFinset (2*o.distances) ∧ o.chosen.Nodup ∧
      o.maxima + o.chosen.length = o.distances := by
  induction fuel generalizing l with
  | zero =>
    have he : l = [] := by simpa using hlen
    subst l
    exact ⟨.stop,List.nodup_nil,rfl⟩
  | succ k ih =>
    cases l with
    | nil => exact ⟨.stop,List.nodup_nil,rfl⟩
    | cons x l =>
      let A := x::l
      let e := (pick x l).1
      let S := rows A
      let R := N.removed u α S e.key
      let b := screen e.pos (2*α*e.cost) A
      let o := loop α k b.1
      have hm : e ∈ A := (pick_spec x l).1
      have he : e.key ∈ S := row_mem.mpr ⟨e,hm,rfl⟩
      have hmax : ∀ f ∈ S, N.w f ≤ N.w e.key := by
        intro f hf
        obtain ⟨a,ha,rfl⟩ := row_mem.mp hf
        rw [← (ht _ ha).2,← (ht _ hm).2]
        exact Rat.cast_le.mpr ((pick_spec x l).2.1 _ ha)
      have hrem : e.key ∈ R := removed_self (Rat.cast_nonneg.mpr hα) he
      have smaller := card_lt_card (sdiff_ssubset
        (show R ⊆ S from fun _ h => (mem_removed.mp h).1) ⟨_,hrem⟩)
      have sub : b.1.Sublist A := by
        unfold b
        rw [(screen_spec ..).1]
        exact List.filter_sublist
      have hn' := hn.sublist (sub.map Row.key)
      have hb : rows b.1 = S \ R := screen_refines hm hs ht _
      have hl : b.1.length ≤ k := by
        rw [← hb,rows_size hn',show S.card = A.length from rows_size hn] at smaller
        exact Nat.le_of_lt_succ (smaller.trans_le hlen)
      obtain ⟨hd,ho,hc⟩ := ih b.1 hl hn' (fun r hr => ht r (sub.subset hr))
      rw [hb] at hd
      have hd' := Delete.step e.key he hmax hd
      have he' : e.key ∉ o.chosen := fun hy =>
        (mem_sdiff.mp (hd.sub (List.mem_toFinset.mpr hy))).2 hrem
      have hb' : b.2 = A.length := (screen_spec ..).2
      have hcard : S.card = A.length := rows_size hn
      change N.Delete u α S (e.key::o.chosen).toFinset (2*(b.2+o.distances)) ∧
        (e.key::o.chosen).Nodup ∧
        (pick x l).2 + o.maxima + (e.key::o.chosen).length = b.2 + o.distances
      refine ⟨?_,List.nodup_cons.mpr ⟨he',ho⟩,?_⟩
      · rw [List.toFinset_cons,mul_add,hb',← hcard]
        exact hd'
      · rw [List.length_cons,hb',(pick_spec ..).2.2]
        change o.maxima + o.chosen.length = o.distances at hc
        unfold A
        rw [List.length_cons]
        omega
end LocalError.Network
