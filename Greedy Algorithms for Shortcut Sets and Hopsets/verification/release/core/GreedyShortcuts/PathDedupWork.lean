import GreedyShortcuts.PathOutputLinear

/-! Deterministic linear deduplication of bounded word pairs. One dense array
groups by the first coordinate. A second array records which destinations
have been emitted for the current source, using the source index plus one as
its timestamp. Each source header and input record is handled once. -/
namespace GreedyShortcuts.PathOutput

open Finset PathFour
variable {α : Type}

private def read (a : Array α) (i : ℕ) (fallback : α) : α := a[i]?.getD fallback

@[simp] private theorem read_replicate_default (m i : ℕ) (x : α) :
    read (Array.replicate m x) i x = x := by
  rw [read,Array.getElem?_replicate]
  split_ifs <;> rfl

private theorem read_modify_of_ne (a : Array α) {i j : ℕ} (h : i ≠ j) (f : α → α) (fallback : α) :
    read (a.modify i f) j fallback = read a j fallback := by
  simp [read,Array.getElem?_modify,h]

private theorem read_modify_self (a : Array α) (i : ℕ) (hi : i < a.size) (f : α → α) (fallback : α) :
    read (a.modify i f) i fallback = f (read a i fallback) := by
  simp [read,Array.getElem?_modify,Array.getElem?_eq_getElem hi]

private def buckets (m : ℕ) : List (ℕ × ℕ) → Array (List ℕ)
  | [] => Array.replicate m []
  | (u,v)::es => (buckets m es).modify u (v::·)

private theorem buckets_size (m : ℕ) (es : List (ℕ × ℕ)) : (buckets m es).size = m := by
  induction es <;> simp_all [buckets,Array.size_modify]

private theorem bucket_read (m : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) (hi : i < m) :
    read (buckets m es) i [] = es.filterMap (fun e => if e.1=i then some e.2 else none) := by
  induction es with
  | nil => simp [buckets]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [buckets,List.filterMap_cons]
    by_cases h : u=i
    · subst u
      rw [read_modify_self _ i (by rw [buckets_size]; exact hi),ih]
      simp
    · rw [read_modify_of_ne _ h,ih,ite_eq_right h]

private theorem bucket_pair_iff (m : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) (hi : i < m) :
    j ∈ read (buckets m es) i [] ↔ (i,j) ∈ es := by
  rw [bucket_read m es i hi,List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,he,h⟩
    split_ifs at h with h'
    · have hu : u=i := h'
      have hv : v=j := Option.some.inj h
      rwa [← hu,← hv]
  · intro h
    exact ⟨(i,j),h,by simp⟩

private theorem bucket_lengths (m : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es,e.1 < m) :
    ∑ i ∈ range m,(read (buckets m es) i []).length = es.length := by
  induction es with
  | nil => simp [buckets]
  | cons e es ih =>
    have ht := ih (fun e hm => he e (List.mem_cons_of_mem _ hm))
    have hf : e.1 < m := he e (List.mem_cons_self)
    calc
      _ = ∑ i ∈ range m,((if e.1=i then 1 else 0)+(read (buckets m es) i []).length) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        rw [bucket_read m (e::es) i h,bucket_read m es i h,List.filterMap_cons]
        split_ifs <;> simp [Nat.add_comm]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite_eq _ e.1 _]
        simp [hf,ht,Nat.add_comm]

private structure ScanResult (α : Type) where
  stamps : Array ℕ
  values : List α
  work : ℕ

private def scan (tag : ℕ) : List ℕ → Array ℕ → ScanResult ℕ
  | [],a => ⟨a,[],8⟩
  | j::js,a =>
    if read a j 0 = tag then
      let next := scan tag js a
      ⟨next.stamps,next.values,32+next.work⟩
    else
      let next := scan tag js (a.modify j (fun _ => tag))
      ⟨next.stamps,j::next.values,32+next.work⟩

private theorem scan_spec (tag : ℕ) (js : List ℕ) (a : Array ℕ) (hjs : ∀ j ∈ js,j < a.size) :
    let result := scan tag js a
    result.stamps.size = a.size ∧ result.values.Nodup ∧ result.work = 8+32*js.length ∧
      (∀ j, j ∈ result.values ↔ j ∈ js ∧ read a j 0 ≠ tag) ∧
      (∀ j, read result.stamps j 0 = if j ∈ js then tag else read a j 0) := by
  induction js generalizing a with
  | nil => simp [scan]
  | cons j js ih =>
    have hj := hjs j List.mem_cons_self
    have htail : ∀ k ∈ js,k < a.size := fun k hk => hjs k (List.mem_cons_of_mem _ hk)
    rw [scan]
    split_ifs with hseen
    · obtain ⟨hs,hn,hw,hm,hstamp⟩ := ih a htail
      refine ⟨hs,hn,by simp only [List.length_cons,hw]; omega,?_,?_⟩
      · intro k
        rw [hm k]
        by_cases hk : k=j
        · subst k
          simp [hseen]
        · simp [hk]
      · intro k
        rw [hstamp k]
        by_cases hk : k=j
        · subst k
          split_ifs <;> simp_all
        · simp [hk]
    · let next := a.modify j (fun _ => tag)
      have hsize : next.size = a.size := Array.size_modify
      obtain ⟨hs,hn,hw,hm,hstamp⟩ := ih next (fun k hk => by rw [hsize]; exact htail k hk)
      have hself : read next j 0 = tag := read_modify_self a j hj _ _
      have hnot : j ∉ (scan tag js next).values := fun h => ((hm j).mp h).2 hself
      refine ⟨hs.trans hsize,List.nodup_cons.mpr ⟨hnot,hn⟩,
        by change 32+(scan tag js next).work = 8+32*(j::js).length
           rw [hw,List.length_cons]; omega,?_,?_⟩
      · intro k
        change k ∈ j::(scan tag js next).values ↔ k ∈ j::js ∧ read a k 0 ≠ tag
        simp only [List.mem_cons,hm]
        by_cases hk : k=j
        · subst k
          simp [hseen]
        · have hread : read next k 0 = read a k 0 := read_modify_of_ne _ (Ne.symm hk) _ _
          simp [hk,hread]
      · intro k
        rw [hstamp]
        by_cases hk : k=j
        · subst k
          split_ifs <;> simp_all
        · have hread : read next k 0 = read a k 0 := read_modify_of_ne _ (Ne.symm hk) _ _
          simp [hk,hread]

private def collect (m : ℕ) (table : Array (List ℕ)) : ℕ → ScanResult (ℕ × ℕ)
  | 0 => ⟨Array.replicate m 0,[],8+8*m⟩
  | i+1 =>
    let old := collect m table i
    let current := scan (i+1) (read table i []) old.stamps
    ⟨current.stamps,current.values.map (fun j => (i,j)) ++ old.values,
      16+old.work+current.work+16*current.values.length⟩

private theorem collect_spec (m : ℕ) (table : Array (List ℕ)) (n : ℕ)
    (hvalid : ∀ i < n, ∀ j ∈ read table i [], j < m) :
    let result := collect m table n
    result.stamps.size = m ∧ result.values.Nodup ∧
      result.work ≤ 8+8*m+24*n+48*(∑ i ∈ range n,(read table i []).length) ∧
      (∀ j, read result.stamps j 0 ≤ n) ∧
      ∀ q, q ∈ result.values ↔ q.1 < n ∧ q.2 ∈ read table q.1 [] := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    obtain ⟨hsize,hnodup,hwork,hstamps,hmem⟩ :=
      ih (fun i hi j hj => hvalid i (by omega) j hj)
    let a := (collect m table n).stamps
    let js := read table n []
    let next := scan (n+1) js a
    obtain ⟨hs,hn,hw,hm,ht⟩ := scan_spec (n+1) js a (fun j hj => by
      rw [show a.size=m from hsize]; exact hvalid n (by omega) j hj)
    have hnew : ∀ j, j ∈ next.values ↔ j ∈ js := by
      intro j
      have h : read a j 0 ≠ n+1 := by have := hstamps j; change read a j 0 ≤ n at this; omega
      exact (hm j).trans (by simp [h])
    have hlen : next.values.length ≤ js.length := by
      rw [← List.toFinset_card_of_nodup hn]
      exact (Finset.card_le_card (s:=next.values.toFinset) (t:=js.toFinset)
        (fun _ h => List.mem_toFinset.mpr ((hnew _).mp (List.mem_toFinset.mp h)))).trans
        (List.toFinset_card_le _)
    have hinj : Function.Injective (fun j : ℕ => (n,j)) := fun _ _ h => congrArg Prod.snd h
    have hpart : ∀ q : ℕ × ℕ, q ∈ next.values.map (fun j => (n,j)) ↔ q.1=n ∧ q.2 ∈ js := by
      rintro ⟨i,j⟩
      simp only [List.mem_map]
      constructor
      · rintro ⟨k,hk,he⟩
        have hh := Prod.mk.inj he
        exact ⟨hh.1.symm,hh.2 ▸ (hnew k).mp hk⟩
      · rintro ⟨rfl,hj⟩
        exact ⟨j,(hnew j).mpr hj,rfl⟩
    change next.stamps.size = m ∧
      (next.values.map (fun j => (n,j)) ++ (collect m table n).values).Nodup ∧
      16+(collect m table n).work+next.work+16*next.values.length ≤ _ ∧
      (∀ j, read next.stamps j 0 ≤ n+1) ∧ _
    refine ⟨hs.trans hsize,List.nodup_append.mpr ⟨hn.map hinj,hnodup,?_⟩,?_,?_,?_⟩
    · intro e he e' he' h
      have h₁ := (hpart e).mp he
      have h₂ := (hmem e').mp he'
      rw [h] at h₁
      omega
    · change (collect m table n).work ≤ 8+8*m+24*n+48*(∑ i ∈ range n,(read table i []).length) at hwork
      rw [sum_range_succ,show next.work = 8+32*js.length from hw]
      change 16+(collect m table n).work+(8+32*js.length)+16*next.values.length ≤
         8+8*m+24*(n+1)+48*((∑ i ∈ range n,(read table i []).length)+js.length)
      omega
    · intro j
      rw [show read next.stamps j 0 = if j ∈ js then n+1 else read a j 0 from ht j]
      split_ifs
      · exact le_rfl
      · exact (hstamps j).trans (Nat.le_succ _)
    · intro q
      change q ∈ next.values.map (fun j => (n,j)) ++ (collect m table n).values ↔ _
      rw [List.mem_append,hpart,hmem]
      constructor
      · rintro (⟨rfl,hq⟩ | ⟨hq,hq'⟩)
        · exact ⟨by omega,hq⟩
        · exact ⟨by omega,hq'⟩
      · rintro ⟨hi,hi'⟩
        by_cases hq : q.1=n
        · exact Or.inl ⟨hq,by simpa only [hq] using hi'⟩
        · exact Or.inr ⟨by omega,hi'⟩

/-- The distinct output and an explicit budget for the two passes. The
bucket pass initializes `m` list heads (eight units per bucket) and does
one lookup, prepend and update per input record (sixteen units). The
collection pass counts its own array initialization, scans and copies. -/
def deduplicate (m : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ :=
  let result := collect m (buckets m es) m
  (result.values,8+8*m+16*es.length+result.work)

theorem deduplicate_spec (m : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es,e.1 < m ∧ e.2 < m) :
    (deduplicate m es).1.Nodup ∧
      (deduplicate m es).1.toFinset = es.toFinset ∧
      (deduplicate m es).2 ≤ 16+40*m+64*es.length := by
  let T := buckets m es
  have hv (i) (hi : i < m) (j) (hj : j ∈ read T i []) : j < m :=
    (he (i,j) ((bucket_pair_iff m es i j hi).mp hj)).2
  obtain ⟨_,hn,hw,_,hm⟩ := collect_spec m T m hv
  refine ⟨hn,?_,?_⟩
  · ext q
    simp only [List.mem_toFinset]
    change q ∈ (collect m T m).values ↔ q ∈ es
    rw [hm]
    exact ⟨fun ⟨h,h'⟩ => (bucket_pair_iff m es _ _ h).mp h',
      fun h => ⟨(he q h).1,(bucket_pair_iff m es _ _ (he q h).1).mpr h⟩⟩
  · rw [show ∑ i ∈ range m,(read T i []).length = es.length from
      bucket_lengths m es (fun e h => (he e h).1)] at hw
    change 8+8*m+16*es.length+(collect m T m).work ≤ _
    omega

/-- Actual executable edge list, with each closure edge appearing once. -/
def distinctOutput (m : ℕ) : List (ℕ × ℕ) :=
  (deduplicate m (generate m).output).1

theorem distinctOutput_spec (m : ℕ) :
    (distinctOutput m).Nodup ∧ (distinctOutput m).toFinset = (generate m).output.toFinset :=
  let h := deduplicate_spec m (generate m).output fun _ he =>
    let h := generate_forward m he
    ⟨h.1.trans h.2,h.2⟩
  ⟨h.1,h.2.1⟩

def distinctWork (m : ℕ) : ℕ := (generate m).work+(deduplicate m (generate m).output).2

theorem distinctWork_spec (m : ℕ) :
    distinctWork m ≤ 121+75000*m*(height m+1) ∧
    distinctWork m ≤ 80000+340000*(distinctOutput m).length := by
  have hdedup := (deduplicate_spec m (generate m).output fun e he =>
    let h := generate_forward m he
    ⟨h.1.trans h.2,h.2⟩).2.2
  have hgen := generate_work m
  have hlinear := generate_work_output_linear m
  have hlen := Program.length_output_le_work (generate m)
  have hcard := generate_card_lower m
  rw [← (distinctOutput_spec m).2,List.toFinset_card_of_nodup (distinctOutput_spec m).1] at hlinear hcard
  unfold distinctWork
  constructor
  · nlinarith [Nat.mul_le_mul_left m (Nat.succ_pos (height m))]
  · omega

end GreedyShortcuts.PathOutput
