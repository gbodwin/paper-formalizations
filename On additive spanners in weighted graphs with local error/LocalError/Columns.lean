import LocalError.TwoTies
namespace LocalError.TwoDP
open Finset SimpleGraph Ordered DP
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {vs : List V}

abbrev Columns (G : SimpleGraph V) := List (Σ t : V, Trace G t)

def store (vs : List V) (S : Finset V) (f : (t : V) → Trace G t) : Columns G :=
  (vs.filter fun t => decide (t ∈ S)).map fun t => ⟨t,f t⟩

def column (t : V) : Columns G → Trace G t
  | [] => ⟨[],⟨0,0⟩⟩
  | ⟨a,x⟩::xs => if h : a = t then h ▸ x else column t xs

theorem column_eq (hv : ∀ v, v ∈ vs) {S : Finset V} {t : V} (ht : t ∈ S)
    (f : (u : V) → Trace G u) : column t (store vs S f) = f t := by
  have hm : t ∈ vs.filter (fun u => decide (u ∈ S)) :=
    List.mem_filter.mpr ⟨hv t,decide_eq_true ht⟩
  unfold store
  generalize vs.filter (fun u => decide (u ∈ S)) = l at hm ⊢
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : a = t
    · subst a; simp [column]
    rw [List.map_cons,column,dite_eq_right h]
    exact ih ((List.mem_cons.mp hm).resolve_left (Ne.symm h))

def charge (cols : Columns G) := total cols fun x => x.2.bill

theorem size_eq (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (S : Finset V)
    (f : (t : V) → Trace G t) : (store vs S f).length = S.card := by
  rw [store,List.length_map,← List.toFinset_card_of_nodup (hd.filter _)]
  congr 1
  ext; simp [hv]

variable [Fintype V] [DecidableRel G.Adj]

def peaks (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (w : Sym2 V → ℚ) (t : V) : Trace G t :=
  TwoDP.sweep vs (fun _ => Pairwise.key w) (Fintype.card V-1)

def hops (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (w : Sym2 V → ℚ) (t : V) : Trace G t :=
  TwoDP.sweep vs (fun _ => DP.score w) (Fintype.card V-1)

theorem store_work {B : Type} [LinearOrder B] (hv : ∀ v, v ∈ vs) (hd : vs.Nodup)
    (S : Finset V) (rank : (t s : V) → G.Walk s t → B) :
    let h := Fintype.card V-1
    let xs := store vs S (fun t => TwoDP.sweep vs (rank t) h)
    Bill.ok h (xs.length * scans (Fintype.card V) 0) (charge xs) := by
  have he : vs.toFinset = univ := by ext; simp [hv]
  have hl := (List.toFinset_card_of_nodup hd).symm
  rw [he,card_univ] at hl
  apply total_ok
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  simpa [scans,hl] using (sweep_work hv (rank t) (Fintype.card V-1)).2

def firsts (xs : Columns G) (t : V) :=
  univ.biUnion (firstEdge (⟨(column t xs).rows,0⟩ : Stage G t))

theorem firsts_eq (hv : ∀ v, v ∈ vs) (w : Sym2 V → ℚ) (S : Finset V) :
    S.biUnion (firsts (store vs S (hops G vs w))) =
      S.biUnion (fun t => (DP.tree G vs w t).edges) := by
  apply biUnion_congr rfl
  intro t ht
  unfold firsts
  rw [column_eq hv ht,hops,hop_rows]
  rfl

end LocalError.TwoDP
