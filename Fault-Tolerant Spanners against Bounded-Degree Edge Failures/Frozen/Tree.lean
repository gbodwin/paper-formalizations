prelude
import Degree

/-! A family of obstruction graphs with a matching of shortcuts. -/
namespace Tree
open JointCover Fabric Host Transfer Traces Ports

abbrev Addr := List (Nat × Nat)
def layer (d B : Nat) (e : Addr) :=
  (List.range d).flatMap fun i => (List.range B).map fun j => (i,j)::e

def tree (d B : Nat) : Nat → List Addr
  | 0 => [[]]
  | k+1 => [] :: (tree d B k).flatMap (layer d B)

def words (B k : Nat) : Code Addr :=
  fun a => if a.1.length < k then
    (List.range B).map (fun j => ((a.2,j)::a.1,false)) else []

def base (B k : Nat) : Addr → Nat
  | [] => 0
  | (_,j)::l => base B k l + j*B^(k-(l.length+1))

def position (B k : Nat) (a : Pin Addr) :=
  base B k a.1 + if a.2 then B^(k-a.1.length) else 0

variable {d B k : Nat} {e : Addr} {j : Job Addr}
theorem parent {x : Addr} :
    x ∈ layer d B e ↔ ∃ i < d, ∃ r < B, (i,r)::e = x := by
  simp [layer]

theorem root (d B k : Nat) : [] ∈ tree d B k := by
  cases k <;> simp [tree]

theorem depth (he : e ∈ tree d B k) : e.length ≤ k := by
  induction k generalizing e with
  | zero => simp [tree] at he; simp [he]
  | succ k ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · simp
    obtain ⟨v,hv,hc⟩ := List.mem_flatMap.mp hm
    obtain ⟨_,_,_,_,rfl⟩ := parent.mp hc
    exact Nat.succ_le_succ (ih hv)

theorem shrink (he : e ∈ tree d B (k+1)) (hl : e.length < k+1) : e ∈ tree d B k := by
  induction k generalizing e with
  | zero =>
    have h : e = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e; exact root _ _ _
  | succ k ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · exact root _ _ _
    obtain ⟨v,hv,hc⟩ := List.mem_flatMap.mp hm
    obtain ⟨i,hi,r,hr,rfl⟩ := parent.mp hc
    rw [List.length_cons] at hl
    exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
      ⟨v,ih hv (by omega),parent.mpr ⟨i,hi,r,hr,rfl⟩⟩))

theorem unique (d B k : Nat) : (tree d B k).Nodup := by
  induction k with
  | zero => simp [tree]
  | succ k ih =>
    apply List.nodup_cons.mpr
    constructor
    · simp [layer]
    refine Grid.uniqJoin ih List.tail ?_ ?_
    · intro x
      refine Grid.uniqJoin List.nodup_range (fun y : Addr => (y.headD (0,0)).1) ?_ ?_
      · intro i
        exact Grid.uniqMap List.nodup_range (by simp)
      · intro i y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        rfl
    · intro x y hy
      obtain ⟨_,_,_,_,rfl⟩ := parent.mp hy
      rfl

theorem tree_size (d B k : Nat) : (tree d B k).length ≤ (d*B+1)^k := by
  induction k with
  | zero => simp [tree]
  | succ k ih =>
    have h (e : Addr) : (layer d B e).length ≤ d*B := by
      have h := length_budget (xs := List.range d)
        (g := fun i => (List.range B).map fun j => (i,j)::e) (L := B) (by simp)
      rwa [List.length_range] at h
    have hb := length_budget (xs := tree d B k) (g := layer d B) (L := d*B) (fun e _ => h e)
    have h1 : 1 ≤ (d*B+1)^k := Nat.pow_pos (Nat.succ_pos _)
    rw [tree,List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.le_trans hb (Nat.mul_le_mul_right _ ih)) h1

theorem owner (hj : j ∈ names (tree d B k) d) : j.1 ∈ tree d B k ∧ j.2 < d := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨he,List.mem_range.mp hi⟩

theorem certify (d B k : Nat) : Valid (tree d B k) d B 1 (words B k) := by
  constructor
  · intro j hj a ha
    obtain ⟨he,hi⟩ := owner hj
    unfold words at ha
    split at ha
    next hl =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      cases k with
      | zero => contradiction
      | succ k =>
        exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
          ⟨j.1,shrink he hl,parent.mpr ⟨j.2,hi,r,List.mem_range.mp hr,rfl⟩⟩))
    next => contradiction
  · intro j _
    unfold words
    split <;> simp
  · intro a
    have hn : (names (tree d B k) d).Nodup := by
      apply Grid.uniqJoin (unique d B k) Prod.fst
      · intro x; exact Grid.uniqMap List.nodup_range (by simp)
      · intro x y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        rfl
    let ls := fun j => (words B k j).map Prod.fst
    have hu : ((names (tree d B k) d).flatMap ls).Nodup := by
      refine Grid.uniqJoin hn (fun e => (e.tail,(e.headD (0,0)).1)) ?_ ?_
      · intro j
        unfold ls words
        split
        · rw [List.map_map]
          exact Grid.uniqMap List.nodup_range (by simp)
        · simp
      · intro j v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        unfold words at ha
        split at ha
        next =>
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
          rfl
        next => contradiction
    have h := oneHit hu a
    rw [mjoin] at h
    simpa only [ls,mapMass] using h

theorem join_equal (j : Job Addr) (n r : Nat) (a b : Pin Addr)
    (ha : position B k a = base B k j.1 + r*B^(k-(j.1.length+1)))
    (hb : position B k b = base B k j.1 + (r+n)*B^(k-(j.1.length+1)))
    {g : Gap Addr} (hg : g ∈ gaps a b
      ((List.range' r n).map fun i => ((j.2,i)::j.1,false))) :
    position B k g.1 = position B k g.2 := by
  induction n generalizing a r with
  | zero =>
    obtain rfl := List.mem_singleton.mp hg
    exact ha.trans hb.symm
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,gaps] at hg
    rcases List.mem_cons.mp hg with rfl|ht
    · simpa [position,base] using ha
    apply ih (r+1) _ _ _ ht
    · simp [position,opp,base,Nat.succ_mul,Nat.add_assoc]
    · rwa [show r+1+n = r+(n+1) by omega]

theorem unit_gap {g : Gap Addr} (hg : g ∈ graph (tree d B k) d (words B k)) :
    position B k g.1 ≤ position B k g.2 + 1 ∧
    position B k g.2 ≤ position B k g.1 + 1 := by
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hg
  have hn := depth (owner hj).1
  unfold row words at hm
  split at hm
  next hl =>
    rw [List.range_eq_range'] at hm
    have he : position B k g.1 = position B k g.2 := by
      apply join_equal j B 0 (j.1,false) (j.1,true) _ _ hm
      · simp [position]
      · simp only [position,ite_true,Nat.zero_add]
        rw [show k-j.1.length = k-(j.1.length+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    omega
  next hl =>
    obtain rfl := List.mem_singleton.mp hm
    simp [position,show k-j.1.length = 0 by omega]
    omega

theorem lipschitz {v w : Pin Addr} {l : List (Gap Addr)} (h : Trail id v w l)
    (hs : l ⊆ graph (tree d B k) d (words B k)) :
    position B k v ≤ position B k w + l.length ∧ position B k w ≤ position B k v + l.length := by
  induction h with
  | stay => simp
  | step e => exact unit_gap (hs (by simp))
  | flip _ ih => exact (ih hs).symm
  | join _ _ ih ij =>
    have h1 := ih (fun _ h => hs (List.mem_append_left _ h))
    have h2 := ij (fun _ h => hs (List.mem_append_right _ h))
    rw [List.length_append]
    omega

theorem lower {ell : Nat} (hd : 0 < d)
    (hr : DegreeRepair Addr ((d*B+1)^k*2 + (d*B+1)^k*d*(B+1)) d (3*B+2) 18 ell) :
    B^k ≤ ell := by
  have hh : Repair Addr ((d*B+1)^k) d B 1 ell :=
    reduce (sufficient hd hd hr)
  obtain ⟨l,h,hl,hs⟩ := hh _ (unique d B k) (tree_size d B k) _ (certify d B k) [] (root d B k)
  have hh := (lipschitz (d := d) (B := B) (k := k) h (fun _ h => hs _ h)).2
  exact Nat.le_trans (by simpa [position,base] using hh) hl

end Tree
namespace Tree
open JointCover Fabric Host Transfer Traces Ports
variable {d B k : Nat}

theorem polynomial (h : B + 3 ≤ d) (k : Nat) :
    (d*B+1)^k*2 + (d*B+1)^k*d*(B+1) ≤ d^(2*(k+1)) := by
  have hi := Nat.mul_le_mul_left d h
  rw [Nat.mul_add] at hi
  have h1 : d*B+1 ≤ d^2 := by rw [Nat.pow_two]; omega
  have h2 : 2+d*(B+1) ≤ d^2 := by rw [Nat.pow_two,Nat.mul_add]; omega
  rw [Nat.mul_assoc _ d (B+1),← Nat.mul_add,Nat.pow_mul,Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 k) h2

/-- Existence with an explicit matching edge witnessing the lower bound. -/
theorem witness (k : Nat) (h : B+3 ≤ d) :
    ∃ (F : List Addr) (gs : List (Gap Addr)), F.Nodup ∧ [] ∈ F ∧
      (∀ g ∈ gs, g.1.1 ∈ F ∧ g.2.1 ∈ F) ∧
      Regular F gs (d^(2*(k+1))) d (6*d) ∧ OneHop F gs d (3*B+2) 18 ∧
      ∀ l, Safe gs F (.inl ([],false)) (.inl ([],true)) l → B^k ≤ l := by
  have hv := certify d B k
  have hn := unique d B k
  refine ⟨tree d B k,graph (tree d B k) d (words B k),hn,root d B k,fun _ => active hv,
    ⟨?_,fun _ => at_least hn hv,?_⟩,one_hop (by omega) hn hv,?_⟩
  · obtain ⟨ns,hl,hs⟩ := cover_size hv
    have hb := tree_size d B k
    have hc := Nat.add_le_add (Nat.mul_le_mul_right 2 hb)
      (Nat.mul_le_mul_right (B+1) (Nat.mul_le_mul_right d hb))
    exact ⟨ns,Nat.le_trans hl (Nat.le_trans hc (polynomial h k)),hs⟩
  · intro v
    obtain ⟨ns,hl,hs⟩ := at_most hn hv v
    exact ⟨ns,by omega,hs⟩
  · intro l path
    obtain ⟨w,hw,hl,hs⟩ := project_safe path (mem_center.mpr rfl)
    have hh := (lipschitz (d := d) (B := B) (k := k) hw (fun _ h => hs _ h)).2
    exact Nat.le_trans (by simpa [position,base] using hh) hl
end Tree
