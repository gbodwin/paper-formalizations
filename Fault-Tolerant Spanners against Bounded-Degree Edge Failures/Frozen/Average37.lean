prelude
import Scale37
namespace Twin
open JointCover Host Fabric Flow36
variable {A E V : Type}

def send (phys : E → V × V) (s : Nat) (d : Bool) (z : Nat × Word E) :=
  (s * z.1, (if d then rev z.2 else z.2).map (arc phys))

def pool (phys : E → V × V) (P : Twin.Plan A E) (s : Nat) (a : A) :=
  (P (a,false)).map (send phys s false) ++ (P (a,true)).map (send phys s true)

def backflow (g : A → V × V) (phys : E → V × V) (L : Nat)
    (P : Twin.Plan A E) (s : Nat) (a : A) :=
  stack (g a).2 L (pool phys P s a)

def units (P : Twin.Plan A E) (s : Nat) (a : A) := s * weight P a

variable {g : A → V × V} {phys : E → V × V} {G : List E} {P : Twin.Plan A E}
  {xs : List A} {a : A} {L : Nat}

theorem paths (legal : Legal g phys xs G L P) (ha : a ∈ xs) (s : Nat) :
    ∀ z ∈ pool phys P s a, Chain phys G (g a).1 (g a).2 z.2 ∧ z.2.length ≤ L := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨hw,hl⟩ := legal (a,false) ha _ hu
    exact ⟨chain hw,by simpa [send] using hl⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨hw,hl⟩ := legal (a,true) ha _ hu
    exact ⟨chain (reverse hw),by simpa [send,rev] using hl⟩

theorem amount (phys : E → V × V) (P : Twin.Plan A E) (s : Nat) (a : A) :
    mass (pool phys P s a) Prod.fst = units P s a := by
  simp only [pool,appMass,mapMass,send,Tickets.leftScale,units,weight,Nat.mul_add]

theorem outputCost [DecidableEq E] (phys : E → V × V) (P : Twin.Plan A E) (s : Nat) (a : A) (e : E) :
    mass (pool phys P s a) (fun z => z.1 * mass z.2 (cost e)) = s * activity P e a := by
  rw [pool,appMass,mapMass,mapMass]
  simp only [send,ite_true,Bool.false_eq_true,ite_false,projectCost,
    reverseUses,activity,Nat.mul_add,Nat.mul_assoc,Tickets.leftScale]

variable [DecidableEq V] [DecidableEq E]
theorem folded (legal : Legal g phys xs G L P) (ha : a ∈ xs) (s : Nat) :
    (backflow g phys L P s a).length = L ∧
    Balance phys G (delta (g a).2 (units P s a)) (backflow g phys L P s a)
      (delta (g a).1 (units P s a)) ∧
    ∀ e, bill (backflow g phys L P s a) (fun _ => cost e) = s * activity P e a := by
  have h := represent (paths legal ha s)
  simp only [amount,outputCost] at h
  exact h

omit [DecidableEq V] [DecidableEq E] in
theorem total (xs : List A) (P : Twin.Plan A E) (s : Nat) :
    mass xs (units P s) = s * score xs P := Tickets.leftScale xs (weight P) s

variable [DecidableEq A] {D : A → Nat} {c : Nat} {r : Rate}
def Feasible (xs : List A) (G : List E) (D : A → Nat) (c : Nat) (P : Twin.Plan A E) (r : Rate) :=
  0 < r.den ∧ ∀ u ∈ arcs xs G, fits (cap D c) (raw xs P) r u

omit [DecidableEq V] in
theorem eachCap (h : Feasible xs G D c P r) (nd : xs.Nodup) (ha : a ∈ xs) (d : Bool) :
    r.num * mass (P (a,d)) Prod.fst ≤ D a * r.den := by
  have hb := h.2 (.inl (a,d)) (stub_mem.mpr ha)
  rw [fits,stub_use nd ha] at hb
  exact hb

omit [DecidableEq V] in
theorem pairCap (h : Feasible xs G D c P r) (nd : xs.Nodup) (ha : a ∈ xs) :
    units P r.num a ≤ D a * (2*r.den) := by
  rw [units,weight,Nat.mul_add,Nat.two_mul,Nat.mul_add]
  exact Nat.add_le_add (eachCap h nd ha _) (eachCap h nd ha _)

omit [DecidableEq V] in
theorem ceiling (h : Feasible xs G D c P r) (nd : xs.Nodup) :
    r.num * score xs P ≤ (2*mass xs D)*r.den := by
  rw [← total, Nat.mul_comm 2,Nat.mul_assoc,← mscale]
  exact mono (fun _ ha => pairCap h nd ha)

theorem shared (legal : Legal g phys xs G L P) (h : Feasible xs G D c P r)
    {e : E} (he : e ∈ G) :
    mass xs (fun a => bill (backflow g phys L P r.num a) (fun _ => cost e)) ≤ c * (2*r.den) := by
  have one (d : Bool) : r.num * traffic xs P (e,d) ≤ c*r.den := by
    have hb := h.2 (.inr (e,d)) (road_mem.mpr he)
    rw [fits,road_use] at hb
    exact hb
  rw [list_congr (g := fun a => r.num * activity P e a)
    (fun a ha => (folded legal ha r.num).2.2 e),Tickets.leftScale,pooled,Nat.mul_add,
    Nat.two_mul,Nat.mul_add]
  exact Nat.add_le_add (one false) (one true)

theorem convert (legal : Legal g phys xs G L P) (h : Feasible xs G D c P r)
    (nd : xs.Nodup) (active : ∀ a ∈ xs, 0 < D a) :
    Data g phys xs D G L c (2*r.den) (units P r.num) (backflow g phys L P r.num) :=
  ⟨nd,active,Nat.mul_pos (by decide) h.1,fun _ ha => pairCap h nd ha,
    fun _ ha => Nat.le_of_eq (folded legal ha _).1,fun _ ha => (folded legal ha _).2.1,
    fun _ he => shared legal h he⟩
end Twin
