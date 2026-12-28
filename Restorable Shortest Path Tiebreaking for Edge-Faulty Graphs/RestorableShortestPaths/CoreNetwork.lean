import RestorableShortestPaths.CoreSearch
import RestorableShortestPaths.CoreConstructor

/-!
# Adjacency table for the exact-arithmetic RAM

One reverse scan numbers the edges and computes the common scale by
multiplication by three. A second scan inserts both directed records.
The values are proved equal to those of the binary constructor, without
running the binary constructor as part of preprocessing. The unit cost
for exact arithmetic here is significant. The bit model in Theorem 23
charges for each bit and has a different bound.
-/

namespace RestorableShortestPaths.BFS

universe u
variable {V : Type u} {G : Graph V} {E : Route V} {a : Arc V} {x y : V} {d : Int}

abbrev Records (V : Type u) := List (Arc V × Int)

def number : Route V → Int × Records V
  | [] => (1,[])
  | e::E =>
    let tail := number E
    (tail.1*3,(e,tail.1)::tail.2)

theorem number_scale (E : Route V) : (number E).1 = Ternary.scale E := by
  induction E with
  | nil => rfl
  | cons e E ih => rw [Ternary.scale_cons,number]; simp only [ih]

theorem number_length (E : Route V) : (number E).2.length = E.length := by
  induction E <;> simp_all [number]

theorem number_rows (E : Route V) :
    (number E).2 = (E.zip (Binary.construct (fun _ => []) E).nums).map
      (fun z => (z.1,(Binary.value z.2 : Int))) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change (e,(number E).1) :: (number E).2 =
      ((e::E).zip (Binary.build ([] :: Binary.records (fun _ => []) E)).nums).map _
    rw [Binary.build_nums_cons,List.zip_cons_cons,List.map_cons,number_scale,ih]
    rw [← Binary.denominator (fun _ => []) E]
    rfl

variable [DecidableEq V]

theorem numbered (h : Presentation G E) :
    (a,d) ∈ (number E).2 ↔ a ∈ E ∧ d = Ternary.delta E a := by
  rw [number_rows]
  constructor
  · intro hh
    obtain ⟨⟨b,bits⟩,hm,he⟩ := List.mem_map.mp hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hv := (Binary.signed_row (fun _ => []) h hm).1
    rw [Binary.eval_eq] at hv
    exact ⟨(List.of_mem_zip hm).1,hv.symm⟩
  · rintro ⟨ha,rfl⟩
    obtain ⟨bits,hb⟩ := Binary.numerator_for (fun _ => []) ha
    have hv := (Binary.signed_row (fun _ => []) h hb).1
    rw [Binary.eval_eq] at hv
    exact List.mem_map.mpr ⟨_,hb,by simp [hv]⟩

def push (net : Network V) (a : Arc V) (d : Int) : Network V :=
  Function.update net a.1 ((a.2,d)::net a.1)

theorem push_mem (net : Network V) (a : Arc V) (c : Int) :
    (y,d) ∈ push net a c x ↔ ((x,y) = a ∧ d = c) ∨ (y,d) ∈ net x := by
  obtain ⟨u,v⟩ := a
  by_cases he : x = u
  · subst x; simp [push]
  · simp [push,he]

theorem push_volume [Fintype V] (net : Network V) (a : Arc V) (d : Int) :
    volume (push net a d) = volume net + 1 := by
  have he (x : V) : (push net a d x).length =
      (net x).length + if x = a.1 then 1 else 0 := by
    by_cases h : x = a.1
    · subst x; simp [push]
    · simp [push,h]
  unfold volume
  simp only [he,Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp [Finset.filter_eq']

def pack (base : Int) : Records V → Network V
  | [] => fun _ => []
  | (a,d)::R => push (push (pack base R) a (base+d)) a.swap (base + -d)

theorem pack_mem (base : Int) (R : Records V) :
    (y,d) ∈ pack base R x ↔ ∃ a c, (a,c) ∈ R ∧
      (((x,y) = a ∧ d = base + c) ∨ ((x,y) = a.swap ∧ d = base + -c)) := by
  induction R with
  | nil => simp [pack]
  | cons b R ih =>
    obtain ⟨a,c⟩ := b
    rw [pack,push_mem,push_mem,ih]
    constructor
    · rintro (h | h | ⟨b,k,hm,hk⟩)
      · exact ⟨a,c,List.mem_cons_self,Or.inr h⟩
      · exact ⟨a,c,List.mem_cons_self,Or.inl h⟩
      · exact ⟨b,k,List.mem_cons_of_mem _ hm,hk⟩
    · rintro ⟨b,k,hm,hk⟩
      rcases List.mem_cons.mp hm with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact hk.elim (fun h => Or.inr (Or.inl h)) Or.inl
      · exact Or.inr (Or.inr ⟨b,k,h,hk⟩)

theorem pack_volume [Fintype V] (base : Int) (R : Records V) :
    volume (pack base R) = 2 * R.length := by
  induction R with
  | nil => simp [volume,pack]
  | cons b R ih =>
    obtain ⟨a,c⟩ := b
    rw [pack,push_volume,push_volume,ih,List.length_cons]
    omega

def network (E : Route V) : Network V :=
  let out := number E
  pack out.1 out.2

def weights (E : Route V) := perturbed (Ternary.scale E) (Ternary.delta E)

theorem network_represents (h : Presentation G E) : Represents G (weights E) (network E) := by
  intro x y d
  rw [network,pack_mem,number_scale]
  constructor
  · rintro ⟨a,c,hm,he⟩
    obtain ⟨ha,rfl⟩ := (numbered h).mp hm
    refine ⟨sameEdge_adj (a := a) (e := (x,y))
      (he.imp And.left And.left) (h.valid _ ha),?_⟩
    change d = Ternary.scale E + Ternary.delta E (x,y)
    rcases he with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · rw [he]
    · rw [he,Ternary.delta_swap]
  · rintro ⟨ha,rfl⟩
    obtain ⟨a,hm,he⟩ := h.cover ha
    refine ⟨a,_,(numbered h).mpr ⟨hm,rfl⟩,?_⟩
    change (_ ∧ Ternary.scale E + Ternary.delta E (x,y) = _) ∨
        (_ ∧ Ternary.scale E + Ternary.delta E (x,y) = _)
    rcases he with he | he
    · exact Or.inl ⟨he,by rw [he]⟩
    · exact Or.inr ⟨he,by rw [he,Ternary.delta_swap]⟩

theorem network_volume [Fintype V] (E : Route V) : volume (network E) = 2*E.length := by
  rw [network,pack_volume,number_length]

/-- Initializing the n adjacency heads and two scans of m records.
Each second-scan visit performs two directed insertions. -/
def networkWork (n : Nat) (E : Route V) := n + E.length + 2*(number E).2.length

omit [DecidableEq V] in
theorem network_work (n : Nat) (E : Route V) : networkWork n E = n + 3*E.length := by
  rw [networkWork,number_length]
  omega

theorem network_generated (h : Presentation G E) :
    ∃ ρ, Generates G 1 (weights E) ρ ∧ Generated G (weights E) (ρ []) ∧
      RPTS G 1 ρ ∧ FamilyConsistent G 1 ρ ∧ Restorable G 1 ρ := by
  have hatw := Ternary.atw h.cover 1
  obtain ⟨ρ,hρ⟩ := hatw.generate
  obtain ⟨hr,_,hc,ha⟩ := theorem19 hatw hρ
  exact ⟨ρ,hρ,hρ [] (by simp [Valid]) (by simp),hr,hc,ha⟩

end RestorableShortestPaths.BFS
