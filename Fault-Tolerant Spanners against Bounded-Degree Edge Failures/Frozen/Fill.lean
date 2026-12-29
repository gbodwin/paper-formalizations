prelude
import Aligned

/-! Fit the tree obstruction to an exact number of active vertices by
adding isolated components with d+2 or d+3 vertices. -/
namespace ExactOrder
open JointCover Fabric Host Traces Ports Transfer Moving Tree
variable {k B d n i r : Nat} {F : List Addr} {p : Code Addr} {x : Addr}

def spanOK (B k : Nat) (g : Gap Addr) :=
  position B k g.1 ≤ position B k g.2 + 1 ∧ position B k g.2 ≤ position B k g.1 + 1

def count (F : List Addr) (d : Nat) (p : Code Addr) :=
  F.length*2 + (graph F d p).length

structure Family (d B k : Nat) (F : List Addr) (p : Code Addr) : Prop where
  distinct : F.Nodup
  root : [] ∈ F
  valid : Traces.Valid F d B 1 p
  lip : ∀ g ∈ graph F d p, spanOK B k g

def block (x : Addr) (i : Nat) (j : Job Addr) : List (Pin Addr) :=
  if j.2 < i then [(x,false)] else []

theorem block_cap (hi : i ≤ 1) (x e : Addr) (d : Nat) :
    mass (names [x] d) (fun j => mass (block x i j) (fun a => hit e a.1)) ≤ hit e x := by
  simp only [names,List.flatMap_cons,List.flatMap_nil,List.append_nil,mapMass]
  apply one_owner List.nodup_range (j := 0)
  · intro z _
    unfold block
    split <;> simp
  · intro z _ h
    simp [block,show ¬z < i by omega]

theorem block_size (hd : 0 < d) (hi : i ≤ 1) (x : Addr) :
    (graph [x] d (block x i)).length = d+i := by
  simp only [graph,names,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_flatMap,List.map_map,Function.comp_def,row,gap_size]
  change mass (List.range d) (fun r => (block x i (x,r)).length + 1) = _
  rw [mplus,mconst,List.length_range,Nat.mul_one,Nat.add_comm]
  apply congrArg
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl | rfl
  · simp [block,mconst]
  · apply Eq.trans _ (sum_range d 0 hd 1)
    apply list_congr
    intro r _
    by_cases h : r = 0 <;> simp [block,Nat.lt_one_iff,h,eq_comm]

theorem block_lip (hk : k ≤ x.length) (p' : Code Addr)
    (hp : ∀ j ∈ names [x] d, p' j = block x i j)
    (g : Gap Addr) (hg : g ∈ graph [x] d p') : spanOK B k g := by
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hg
  unfold row at hr
  rw [hp j hj] at hr
  have he : j.1 = x := by
    simp only [names,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    rfl
  unfold block at hr
  split at hr
  · simp [he,gaps] at hr
    rcases hr with rfl | rfl <;> simp [spanOK,opp]
  · obtain rfl := List.mem_singleton.mp hr
    simp [spanOK,position,he,show k-x.length = 0 by omega]
    omega

theorem owner_mem {j : Job Addr} (hj : j ∈ names F d) : j.1 ∈ F := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact he

def add (x : Addr) (i : Nat) (p : Code Addr) : Code Addr :=
  fun j => if j.1 = x then block x i j else p j

theorem left_val (j : Job Addr) (hj : j ∈ names [x] d) : add x i p j = block x i j := by
  have he := List.mem_singleton.mp (owner_mem hj)
  simp [add,he]

theorem right_val (hx : x ∉ F) (j : Job Addr) (hj : j ∈ names F d) : add x i p j = p j := by
  have h : j.1 ≠ x := fun he => hx (he ▸ owner_mem hj)
  simp [add,h]

theorem name_split (x : Addr) (F : List Addr) (d : Nat) :
    names (x::F) d = names [x] d ++ names F d := by simp [names]

theorem graph_split (hx : x ∉ F) :
    graph (x::F) d (add x i p) = graph [x] d (block x i) ++ graph F d p := by
  unfold graph
  rw [name_split,List.flatMap_append]
  have aux {l : List (Job Addr)} {f g : Code Addr} (h : ∀ j ∈ l, f j = g j) :
      l.flatMap (row f) = l.flatMap (row g) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,ih (fun y hy => h y (by simp [hy]))]
      simp [row,h j (by simp)]
  rw [aux (l := names [x] d) (f := add x i p) left_val,
    aux (l := names F d) (f := add x i p) (right_val hx)]

theorem insert (h : Family d B k F p) (hB : 0 < B) (hi : i ≤ 1)
    (hx : x ∉ F) (hk : k ≤ x.length) : Family d B k (x::F) (add x i p) := by
  refine ⟨List.nodup_cons.mpr ⟨hx,h.distinct⟩,List.mem_cons_of_mem _ h.root,⟨?_,?_,?_⟩,?_⟩
  · intro j hj a ha
    rw [name_split] at hj
    rcases List.mem_append.mp hj with hz|hz
    · rw [left_val j hz] at ha
      unfold block at ha
      split at ha
      next => obtain rfl := List.mem_singleton.mp ha; exact List.mem_cons.mpr (.inl rfl)
      next => contradiction
    · rw [right_val hx j hz] at ha
      exact List.mem_cons_of_mem _ (h.valid.support j hz a ha)
  · intro j hj
    rw [name_split] at hj
    rcases List.mem_append.mp hj with hz|hz
    · rw [left_val j hz]
      unfold block; split <;> simp <;> omega
    · rw [right_val hx j hz]
      exact h.valid.bound j hz
  · intro e
    let wt := fun (q : Code Addr) j => mass (q j) (fun a => hit e a.1)
    rw [name_split,appMass]
    have h1 : mass (names [x] d) (wt (add x i p)) = mass (names [x] d) (wt (block x i)) := by
      apply list_congr
      intro j hj
      unfold wt; rw [left_val j hj]
    have h2 : mass (names F d) (wt (add x i p)) = mass (names F d) (wt p) := by
      apply list_congr
      intro j hj
      unfold wt; rw [right_val hx j hj]
    change mass (names [x] d) (wt (add x i p)) + mass (names F d) (wt (add x i p)) ≤ _
    rw [h1,h2]
    have hb : mass (names [x] d) (wt (block x i)) ≤ hit e x := block_cap hi x e d
    by_cases he : x = e
    · have hz : mass (names F d) (wt p) = mass (names F d) (fun _ => 0) := by
        apply list_congr
        intro j hj
        have hv : wt p j = mass (p j) (fun _ => 0) := by
          apply list_congr
          intro a ha
          have hn : a.1 ≠ e := fun h' => hx ((h'.trans he.symm) ▸ h.valid.support _ hj _ ha)
          simp [hit,hn]
        rw [hv,mconst,Nat.mul_zero]
      rw [hz,mconst,Nat.mul_zero,Nat.add_zero]
      simpa [hit,he] using hb
    · have hz : hit e x = 0 := by simp [hit,he]
      exact Nat.le_trans (Nat.add_le_add hb (h.valid.cap e)) (by rw [hz]; decide)
  · intro g hg
    rw [graph_split hx] at hg
    rcases List.mem_append.mp hg with hz|hz
    · exact block_lip hk (block x i) (fun _ _ => rfl) g hz
    · exact h.lip g hz

theorem grow (hd : 0 < d) (hB : 0 < B) (h : Family d B k F p) (hi : i ≤ 1) :
    ∃ F' p', Family d B k F' p' ∧ count F' d p' = count F d p + (d+2) + i := by
  let x : Addr := List.replicate (mass F List.length+k+1) (0,0)
  have he : x.length = mass F List.length+k+1 := List.length_replicate
  have hx : x ∉ F := by intro hm; have := summand hm List.length; omega
  refine ⟨_,_,insert h hB hi hx (by omega),?_⟩
  rw [count,count,graph_split hx,List.length_cons,List.length_append,block_size hd hi]
  omega

theorem grow_many (hd : 0 < d) (hB : 0 < B) (h : Family d B k F p) (hi : i ≤ r) :
    ∃ F' p', Family d B k F' p' ∧ count F' d p' = count F d p + r*(d+2) + i := by
  induction r generalizing i with
  | zero => exact ⟨F,p,h,by rw [Nat.zero_mul]; omega⟩
  | succ r ih =>
    obtain ⟨F',p',h',he⟩ := ih (show i-1 ≤ r by omega)
    obtain ⟨G,g,hg,hg'⟩ := grow hd hB h' (show i-(i-1) ≤ 1 by omega)
    exact ⟨G,g,hg,by rw [Nat.succ_mul]; omega⟩

theorem fill (hB : 0 < B) (hd : B+3 ≤ d) (hn : d^(2*(k+1)+2) ≤ n) :
    ∃ F p, Family d B k F p ∧ count F d p = n := by
  have h : Family d B k (tree d B k) (words B k) :=
    ⟨unique d B k,root d B k,certify d B k,fun _ => unit_gap⟩
  let z := count (tree d B k) d (words B k)
  let m := d^(2*(k+1))
  have hz : z ≤ m := by
    have hv := tree_size d B k
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right 2 hv)
      (Nat.le_trans (count_ports h.valid) (Nat.mul_le_mul_right (B+1)
        (Nat.mul_le_mul_right d hv)))) (polynomial hd k)
  have hmid : d*d ≤ m := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : m*4 ≤ n := by
    rw [Nat.pow_add,Nat.pow_two d] at hn
    have hh := Nat.mul_le_mul (show 4 ≤ d by omega) (show 4 ≤ d by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left m (by omega : 4 ≤ d*d)) hn
  have h2 : (d+2)*(d+2) ≤ n-z := by
    have ht := Nat.mul_le_mul_left d (show 4 ≤ d by omega)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  have hr := (Nat.le_div_iff_mul_le (show 0 < d+2 by omega)).mpr h2
  have hi := Nat.mod_lt (n-z) (show 0 < d+2 by omega)
  obtain ⟨F,p,hp,he⟩ := grow_many (by omega) hB h (Nat.le_trans (Nat.le_of_lt hi) hr)
  have he' := Nat.div_add_mod (n-z) (d+2)
  change count F d p = z + (n-z)/(d+2)*(d+2) + (n-z)%(d+2) at he
  rw [Nat.mul_comm _ (d+2)] at he
  exact ⟨F,p,hp,by omega⟩
end ExactOrder
