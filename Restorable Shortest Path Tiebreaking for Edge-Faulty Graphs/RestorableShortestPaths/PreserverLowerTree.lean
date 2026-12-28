import RestorableShortestPaths.LowerRate

/-! Unweighted distance-forcing trees for the stronger existential
tightness in Theorems 24 and 25. Copies share the padding on each branch,
so padding a higher level is paid once per branch, not once per leaf. -/
namespace RestorableShortestPaths.PreserverLower
open AppendixTree
variable {ds : List ℕ}

def padding {d : ℕ} (D : ℕ) (i : Fin d) := (d-1-i.val)*D

def branch {d : ℕ} (D : ℕ) (i : Fin d) := block i ++ List.replicate (padding D i) false

def word : {ds : List ℕ} → Leaf ds → Node
  | _,.stop => []
  | _::ds,.branch i q => branch ds.prod i ++ word q

def labels : {ds : List ℕ} → Leaf ds → List Node
  | _,.stop => []
  | d::ds,.branch i p =>
    let rest := (labels p).map (branch ds.prod i ++ ·)
    if i.val+1<d then List.replicate (i.val+1) true :: rest else rest

def depth : List ℕ → ℕ
  | [] => 0
  | d::ds => d+(d-1)*ds.prod+depth ds

theorem depth_rank (p : Leaf ds) : (word p).length+p.rank=depth ds := by
  induction p with
  | stop => rfl
  | @branch d ds i p ih =>
    have hv : d-1-i.val+i.val=d-1 := by have := i.isLt; omega
    have h := congrArg (· * ds.prod) hv
    rw [Nat.add_mul] at h
    simp only [word,branch,Leaf.rank,depth,List.length_append,block_length,List.length_replicate,padding]
    omega

theorem first_cross {d : ℕ} (i j : Fin d) (D : ℕ) (v : Node) :
    List.replicate (i.val+1) true <+: branch D j ++ v ↔ i < j := by
  simpa only [branch,List.append_assoc] using blocks_cross i j (List.replicate (padding D j) false++v)

theorem branch_prefix {d : ℕ} (i j : Fin d) (D : ℕ) (v w : Node) :
    branch D i ++ v <+: branch D j ++ w ↔ i=j ∧ v <+: w := by
  simp only [branch,List.append_assoc,block_prefix]
  constructor
  · rintro ⟨rfl,z,h⟩
    exact ⟨rfl,z,by simpa [List.append_assoc] using h⟩
  · rintro ⟨rfl,z,rfl⟩
    exact ⟨rfl,z,List.append_assoc ..⟩

theorem cuts (p q : Leaf ds) :
    (∃ a ∈ labels p, a <+: word q) ↔ p.before q := by
  induction p with
  | stop => cases q; simp [labels,Leaf.before]
  | @branch d ds i p ih =>
    cases q with
    | branch j q =>
      simp only [labels,word,Leaf.before]
      have tail : (∃ a ∈ (labels p).map (branch ds.prod i ++ ·), a <+: branch ds.prod j ++ word q) ↔
          i=j ∧ p.before q := by
        constructor
        · rintro ⟨a,ha,hh⟩
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
          have hh' := (branch_prefix ..).mp hh
          exact ⟨hh'.1,(ih q).mp ⟨z,hz,hh'.2⟩⟩
        · rintro ⟨heq,hb⟩
          obtain ⟨z,hz,hh⟩ := (ih q).mpr hb
          exact ⟨_,List.mem_map_of_mem hz,(branch_prefix ..).mpr ⟨heq,hh⟩⟩
      split
      · constructor
        · rintro ⟨z,hz,hh⟩
          rcases List.mem_cons.mp hz with rfl|hz
          · exact .inl ((first_cross ..).mp hh)
          · exact .inr (tail.mp ⟨z,hz,hh⟩)
        · rintro (hl|hr)
          · exact ⟨_,List.mem_cons_self,(first_cross ..).mpr hl⟩
          · obtain ⟨z,hz,hh⟩ := tail.mpr hr
            exact ⟨z,List.mem_cons_of_mem _ hz,hh⟩
      · rename_i h
        have no : ¬ i<j := by have := j.isLt; change ¬ i.val < j.val; omega
        simpa only [no,false_or] using tail

def nodes : List ℕ → Finset Node
  | [] => {[]}
  | d::ds =>
    Finset.univ.biUnion fun i : Fin d =>
      ((Finset.range (branch ds.prod i).length).image (fun k => (branch ds.prod i).take k)) ∪
        (nodes ds).image (branch ds.prod i ++ ·)

theorem node_bound (d : ℕ) (ds : List ℕ) :
    (nodes (d::ds)).card ≤ d*(d+d*ds.prod+(nodes ds).card) := by
  let C := d+d*ds.prod+(nodes ds).card
  have step (i : Fin d) : (branch ds.prod i).length ≤ d+d*ds.prod := by
    simp only [branch,padding,List.length_append,List.length_replicate,block_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  apply (Finset.card_biUnion_le_card_mul _ _ C (fun i _ => ?_)).trans
  · simp [C]
  · refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ Finset.card_image_le)
    exact Finset.card_image_le.trans ((Finset.card_range _).le.trans (step i))

theorem node_count (t f : ℕ) (ht : 1 ≤ t) :
    (nodes (List.replicate f t)).card ≤ (2*f+1)*t^(f+1) := by
  induction f with
  | zero => simpa [nodes] using ht
  | succ f ih =>
    rw [List.replicate_succ]
    refine (node_bound ..).trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _)).trans ?_)
    rw [List.prod_replicate]
    have h := Nat.pow_pos (show 0<t by omega) (n:=f)
    have hl : t ≤ t*t^f := by simpa using Nat.mul_le_mul_left t h
    rw [pow_succ t (f+1),pow_succ t f]
    nlinarith [Nat.mul_le_mul_left t hl]

theorem all_prefix (p : Leaf ds) (k : ℕ) : (word p).take k ∈ nodes ds := by
  induction p generalizing k with
  | stop => simp [word,nodes]
  | @branch d ds i p ih =>
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    by_cases hk : k < (branch ds.prod i).length
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,(List.take_append_of_le_length hk.le).symm⟩
    · apply Finset.mem_union_right
      simp only [word,List.take_append,List.take_of_length_le (Nat.le_of_not_gt hk)]
      exact Finset.mem_image.mpr ⟨_,ih _,rfl⟩

theorem nonempty_label (p : Leaf ds) : ∀ w ∈ labels p, w≠[] := by
  induction p with
  | stop => simp [labels]
  | @branch d ds i p ih =>
    intro w hw
    have child : ∀ w ∈ (labels p).map (branch ds.prod i ++ ·), w≠[] := by
      intro w hu hnil
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
      exact ih z hz (List.append_eq_nil_iff.mp hnil).2
    unfold labels at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl|h
      · simp [List.replicate_succ]
      · exact child _ h
    · exact child _ hw

theorem realized (p : Leaf ds) : ∀ w ∈ labels p, ∃ q : Leaf ds, w <+: word q := by
  induction p with
  | stop => simp [labels]
  | @branch d ds i p ih =>
    intro w hw
    have child : ∀ w ∈ (labels p).map (branch ds.prod i ++ ·), ∃ q : Leaf (d::ds), w <+: word q := by
      intro w hu
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
      obtain ⟨q,hq⟩ := ih z hz
      exact ⟨.branch i q,(branch_prefix ..).mpr ⟨rfl,hq⟩⟩
    unfold labels at hw
    split at hw
    · rename_i h
      rcases List.mem_cons.mp hw with rfl|h'
      · let j : Fin d := ⟨i.val+1,h⟩
        exact ⟨.branch j p,(first_cross i j ds.prod (word p)).mpr (Nat.lt_succ_self _)⟩
      · exact child _ h'
    · exact child _ hw

theorem label_budget (p : Leaf ds) : (labels p).length≤ds.length := by
  induction p with
  | stop => decide
  | branch i p ih => unfold labels; split <;> simp <;> omega

def faults (p : Leaf ds) := (labels p).map edgeOf
def route (p : Leaf ds) := rev (toRoot (word p).reverse)

theorem physical (p q : Leaf ds) :
    (∃ e ∈ faults p, ¬Avoids (route q) e) ↔ p.before q := by
  rw [←cuts]
  constructor
  · rintro ⟨e,hm,he⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact ⟨a,ha,(uses (nonempty_label p _ ha) (word q)).mp (by simpa [route] using he)⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨_,List.mem_map_of_mem ha,by simpa [route] using (uses (nonempty_label p _ ha) (word q)).mpr hp⟩

end RestorableShortestPaths.PreserverLower
