prelude
import GirthResult
namespace Components
open JointCover Fabric Moving Grid Balls
abbrev V (g m : Nat) := Fin g × Fin m
abbrev E (g m : Nat) := V g m × V g m
variable {g m T W : Nat}

def block (m : Nat) (a : Fin g) := (List.finRange m).map (Prod.mk a)
def nodes (g m : Nat) := (List.finRange g).flatMap (block m)
def pairs (g m : Nat) := (nodes g m).flatMap fun x => (block m x.1).map (Prod.mk x)
def input (g m : Nat) := (pairs g m).filter fun e => decide (e.1.2.val < e.2.2.val)
def graph (x y : V g m) := x.1 = y.1 ∧ x ≠ y

@[simp] theorem mem_block (x : V g m) (a : Fin g) : x ∈ block m a ↔ x.1 = a := by
  cases x; simp [block,eq_comm]

@[simp] theorem full (x : V g m) : x ∈ nodes g m := by
  simp [nodes]

@[simp] theorem pair (e : E g m) : e ∈ pairs g m ↔ e.1.1 = e.2.1 := by
  obtain ⟨x,y⟩ := e
  simp [pairs,eq_comm]

@[simp] theorem arc (e : E g m) :
    e ∈ input g m ↔ e.1.1 = e.2.1 ∧ e.1.2.val < e.2.2.val := by simp [input]

theorem block_nd (a : Fin g) : (block m a).Nodup :=
  uniqMap (distinct_indices _) fun _ _ e => (Prod.mk.inj e).2

theorem nodes_nd : (nodes g m).Nodup :=
  uniqJoin (distinct_indices _) Prod.fst block_nd fun _ x h => (mem_block x _).mp h

theorem input_nd : (input g m).Nodup := by
  apply List.filter_sublist.nodup
  refine uniqJoin nodes_nd Prod.fst (fun x => uniqMap (block_nd _) ?_) ?_
  · exact fun _ _ e => (Prod.mk.inj e).2
  · intro x a h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl

theorem count_nodes (g m : Nat) : (nodes g m).length = g*m := by
  rw [nodes,List.length_flatMap]
  simpa [block, mass] using mconst (List.finRange g) m

theorem count_pairs (g m : Nat) : (pairs g m).length = g*m*m := by
  rw [pairs,List.length_flatMap]
  simpa [block, mass,count_nodes] using mconst (nodes g m) m

def order (x y : V g m) := if x.2.val < y.2.val then (x,y) else (y,x)

theorem degree (v : V g m) : m-1 ≤ load id (input g m) v := by
  let ns := (block m v.1).erase v
  have hl : (ns.map (order v)).length = m-1 := by
    rw [List.length_map,List.length_erase_of_mem (by simp)]
    simp [block]
  rw [← hl,← MinDegree.charge]
  apply List.Nodup.length_le_of_subset
  · refine uniqMap (block_nd v.1 |>.erase v) ?_
    intro x y h
    unfold order at h
    split at h <;> split at h <;> simp_all
  intro e he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
  have hf := (mem_block y v.1).mp (List.mem_of_mem_erase hy)
  have hn : y.2.val ≠ v.2.val := fun h =>
    (block_nd v.1).not_mem_erase (a := v) ((show y = v from Prod.ext hf (Fin.ext h)) ▸ hy : v ∈ ns)
  unfold order
  split <;> simp [MinDegree.star,hf] <;> omega

theorem no_peel (ht : T < m-1) (fuel : Nat) :
    MinDegree.run id T fuel (nodes g m) (input g m) = ⟨[],input g m,nodes g m⟩ := by
  cases fuel with
  | zero => rfl
  | succ i =>
    have hn : (nodes g m).find? (fun v => decide (load id (input g m) v ≤ T)) = none := by
      exact List.find?_eq_none.mpr fun v _ => by simpa using Nat.lt_of_lt_of_le ht (degree v)
    rw [MinDegree.run,hn]

theorem component {x y : V g m} {l : List (E g m)}
    (ht : Trail id x y l) (hl : ∀ e ∈ l, ValidArc graph e) : x.1 = y.1 := by
  induction ht with
  | stay => rfl
  | step a =>
    rcases hl a List.mem_cons_self with h|h
    · exact congrArg Prod.fst h
    · exact h.1
  | flip _ ih => exact (ih hl).symm
  | join _ _ ih ij =>
    exact (ih (fun _ he => hl _ (List.mem_append_left _ he))).trans
      (ij (fun _ he => hl _ (List.mem_append_right _ he)))

theorem cover (x : V g m) :
    (∀ y, Near graph (fun _ => 0) 1 (x,y) → y ∈ block m x.1) ∧
    (∀ y ∈ block m x.1, Near graph (fun _ => 0) 1 (x,y)) ∧
    ∀ a, x ∈ block m a ↔ a = x.1 := by
  refine ⟨?_,?_,fun a => (mem_block x a).trans eq_comm⟩
  · rintro y ⟨l,ht,hl,_⟩
    exact (mem_block _ _).mpr (component ht hl).symm
  · intro y hy
    by_cases h : x = y
    · subst y; exact ⟨[],.stay _,by simp,by simp⟩
    · have e : ValidArc graph (x,y) := .inr ⟨((mem_block _ _).mp hy).symm,h⟩
      exact ⟨[(x,y)],.step _,by simpa using e,by simp⟩

abbrev Job (g m : Nat) := E g m × Nat
def tip (s : Bool) (a : E g m) := if s then a.2 else a.1
def hub (j : Job g m) : V g m :=
  (j.1.1.1, if h : j.2 < m then ⟨j.2,h⟩ else j.1.1.2)
def arm (s : Bool) (j : Job g m) := (tip s j.1,hub j)
def via (j : Job g m) := [arm false j,arm true j]

theorem route {J : List (Job g m)} (hp : Palette.Proper tip J)
    (hb : ∀ j ∈ J, j.2 < m) (e : E g m) : mass (J.flatMap via) (physical e) ≤ 4 := by
  have bound (a : E g m) (t : Bool) : mass J (fun j => hit a (arm t j)) ≤ 1 := by
    have hn : (J.map (arm t)).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (hp t)
      intro x y hx hy he eq
      apply he (Prod.mk.inj eq).1
      have hv := congrArg (fun z : V g m => z.2.val) (Prod.mk.inj eq).2
      simpa [hub,hb x hx,hb y hy] using hv
    simpa only [mapMass] using oneHit hn a
  have aux (a : E g m) : mass (J.flatMap via) (hit a) ≤ 2 := by
    rw [mjoin]
    simp only [via,mcons,mnil,Nat.add_zero,mplus]
    exact Nat.add_le_add (bound a false) (bound a true)
  unfold physical
  rw [mplus]; exact Nat.add_le_add (aux _) (aux _)

theorem routable {h : Nat} {D : List (E g m)} (hw : W ≤ m)
    (hu : WeightedUnit (fun _ => W) D) (hd : Local graph h D) :
    Routed graph D 4 1 8 := by
  obtain ⟨J,hJ,hp,hb⟩ := Palette.color tip D (b := W) hu
  refine ⟨J.map (fun j => (j.1,via j)),by simpa [Function.comp_def] using hJ,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have hm : j.1 ∈ D := hJ ▸ List.mem_map_of_mem (f := Prod.fst) hj
    obtain ⟨l,ht,hl,_⟩ := hd j.1 hm
    have ok (x : V g m) (hx : x.1 = j.1.1.1) : ValidArc graph (x,hub j) := by
      by_cases he : x = hub j
      · exact .inl he
      · exact .inr ⟨hx,he⟩
    refine ⟨.join (.step (arm false j)) (.flip (.step (arm true j))),?_,Nat.le_refl _⟩
    intro e he
    change e ∈ via j at he
    simp [via] at he
    rcases he with rfl|rfl
    · exact ok _ rfl
    · exact ok _ (component ht hl).symm
  · intro e
    rw [used,List.flatMap_map]
    exact Nat.mul_le_mul_right 2 (route hp (fun j hj => Nat.lt_of_lt_of_le (hb j hj) hw) e)

theorem expansion {s h K : Nat} (hw : W ≤ m) (hh : 4 ≤ s*h) (hk : 8 ≤ K) :
    Expansion (graph (g := g) (m := m)) (WeightedUnit (fun _ => W)) h s 1 K := by
  apply route_to_expansion
  intro D hu hd
  obtain ⟨p,hp,hr,hc⟩ := routable hw hu hd
  exact ⟨p,hp,fun j hj => ⟨(hr j hj).1,(hr j hj).2.1,Nat.le_trans (hr j hj).2.2 hh⟩,
    fun e => Nat.le_trans (hc e) hk⟩
end Components
