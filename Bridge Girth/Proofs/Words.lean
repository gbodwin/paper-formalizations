import Layers
set_option autoImplicit false
namespace Bridge.Clean.Layers
variable {w k d : Nat} {u t : List Nat}

def words (w : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (List.range w).flatMap fun i => (words w d).map (i::·)

theorem num (w d : Nat) : (words w d).length = w^d := by
  induction d with
  | zero => simp [words]
  | succ d ih => simp [words,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih,Nat.pow_succ']

theorem distinct (w d : Nat) : (words w d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    suffices h : ∀ l : List Nat, l.Nodup →
        (l.flatMap fun i => (words w d).map (i::·)).Nodup from h _ List.nodup_range
    intro l h
    induction l with
    | nil => simp
    | cons i l il =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨mapDistinct ih (fun _ _ _ _ e => (List.cons.inj e).2),il b,?_⟩
      intro x m y n e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,hj,mj⟩ := List.mem_flatMap.mp n
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mj
      exact a ((List.cons.inj e).1.symm ▸ hj)

theorem info (h : u ∈ words w d) : u.length = d ∧ ∀ i ∈ u, i < w := by
  induction d generalizing u with
  | zero => simp [words] at h; simp [h]
  | succ d ih =>
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,a⟩ := ih hl
    simp [e,List.mem_range.mp hi]; exact a

def vertex (u : List Nat) (i : Nat) : V := (i,(0::u).getD i 0)
def arc (u : List Nat) (i : Nat) : P := (vertex u i, vertex u (i+1))
def follows (u : List Nat) (p : P) := p.1 = vertex u p.1.1 ∧ p.2 = vertex u p.2.1
noncomputable def slice (w k : Nat) (u : List Nat) :=
  select (rows w k) (fun z => follows u z.1)

theorem readAt {i : Nat} (hi : i < u.length) : (vertex u (i+1)).2 = u[i] := by
  simp [vertex,List.getD_eq_getElem?_getD,hi]

theorem bad (hk : 2 ≤ k) (hw : k < w) (h : u ∈ words w (k-1)) :
    ¬ unbridged (net w k) (labs w).length (slice w k u) := by
  obtain ⟨len,small⟩ := info h
  have last : vertex u k = (k,0) := by
    simp [vertex,List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (0::u).length ≤ k by simp; omega)]
  have mem : ∀ i, i ≤ k → vertex u i ∈ ground w := by
    intro i hi
    apply groundMem.mpr
    refine ⟨show i < w by omega,?_⟩
    by_cases e : i = k
    · rw [e,last]; exact show 0 < w by omega
    cases i with
    | zero => exact show 0 < w by omega
    | succ i =>
      rw [readAt (by omega)]
      exact small _ (List.getElem_mem _)
  have ok : ∀ i j, i ≤ k → j ≤ k → active k (vertex u i,vertex u j) →
      restrict (net w k) (inc (slice w k u)) (vertex u i,vertex u j) (vertex u i) (vertex u j) := by
    intro i j a b act
    have l := (labMem (p := (vertex u i,vertex u j))).mpr ⟨mem i a,mem j b⟩
    exact ⟨⟨l,act,rfl,rfl⟩,sel.mpr ⟨rowMem.mpr ⟨l,.inl rfl⟩,rfl,rfl⟩,
      sel.mpr ⟨rowMem.mpr ⟨l,.inr ⟨act,rfl⟩⟩,rfl,rfl⟩⟩
  have jmp : (vertex u 0,vertex u k) = jump k := by rw [last]; rfl
  have room : k+1 ≤ (labs w).length := by
    rw [(counts w k).2.1]
    have a := Nat.le_mul_of_pos_right w (show 0 < w by omega)
    have b := Nat.le_mul_of_pos_right (w*w) (show 0 < w*w by omega)
    omega
  intro f
  refine f (r := jump k) (m := k) (v := vertex u) (e := arc u) room
    ⟨⟨by omega,?_,fun i hi => ok i _ (by omega) hi (.inl rfl),fun _ _ => trivial,?_⟩,?_,?_⟩
  · exact jmp ▸ ok 0 k (by omega) (by omega) (.inr jmp)
  · intro i _ eq
    have a : i = 0 := congrArg (fun p : P => p.1.1) eq
    have b : i+1 = k := congrArg (fun p : P => p.2.1) eq
    omega
  · intro i j lt _ eq; exact Nat.ne_of_lt lt (congrArg Prod.fst eq)
  intro i j lt _ eq; exact Nat.ne_of_lt lt (congrArg (fun p : P => p.1.1) eq)

end Bridge.Clean.Layers
