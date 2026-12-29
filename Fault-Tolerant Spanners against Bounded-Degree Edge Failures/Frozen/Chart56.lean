prelude
import Clear55
namespace Pure56
open JointCover Fabric Grid Pad
def width {a n : Nat} (p : Nat) (ha : a≤n) (hn : n≤2^p*a) :
    { w : Nat // 0 < w ∧ w ∣ 2^p ∧ n ≤ w*a ∧ w*a ≤ n*2 } := by
  cases p with
  | zero => exact ⟨1,by decide,Nat.dvd_refl _,hn,by omega⟩
  | succ p =>
    by_cases h : n ≤ 2^p*a
    · let z := width p ha h
      exact ⟨z.val,z.property.1,Nat.dvd_trans z.property.2.1 (Nat.pow_dvd_pow _ (Nat.le_succ p)),z.property.2.2⟩
    · refine ⟨2^(p+1),Nat.two_pow_pos _,Nat.dvd_refl _,hn,?_⟩
      rw [Nat.pow_succ,Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)
termination_by p

def chart {n p : Nat} (T : Nat) (hn : 0<n) (hs : n≤(2^p)^T) : Chart (2^p) T n := by
  cases T with
  | zero =>
    refine ⟨0,Nat.le_refl _,standard (2^p) 0,hs,?_⟩
    change (words (2^p) 0).length ≤ n*2
    rw [word_count,Nat.pow_zero]; omega
  | succ T =>
    by_cases h : n ≤ (2^p)^T
    · let a := chart T hn h
      exact ⟨a.depth,Nat.le_succ_of_le a.limit,a.box,a.enough,a.twice⟩
    · have hs' : n ≤ 2^p * (2^p)^T := by rw [Nat.mul_comm,← Nat.pow_succ]; exact hs
      let w := width p (Nat.le_of_not_ge h) hs'
      refine ⟨T+1,Nat.le_refl _,rectangle (Nat.two_pow_pos p) w.property.1 w.property.2.1 T,?_,?_⟩
      · change n ≤ (rectangleWords (2^p) w.val T).length
        rw [rectangle_count]; exact w.property.2.2.1
      · change (rectangleWords (2^p) w.val T).length ≤ n*2
        rw [rectangle_count]; exact w.property.2.2.2
termination_by T

variable {V X E A J : Type} {b T : Nat} [DecidableEq V]
structure BoxList (J V : Type) (b T : Nat) where
  nodes : J → List V
  distinct : ∀ j, (nodes j).Nodup
  nonempty : ∀ j, 0 < (nodes j).length
  small : ∀ j, (nodes j).length ≤ b^T
  concrete : ∀ j, Chart b T (nodes j).length

variable (B : BoxList J V b T) (j : J)


def chosenBox : Chart b T (B.nodes j).length :=
  B.concrete j
def boxes (_ : J) := (chosenBox B j).box
def arcs := wires (boxes B j) j
def hasNode (v : V) := decide (v ∈ B.nodes j)
def decode := project (B.nodes j) (B.nonempty j) (chosenBox B j).box.nodes
def wireEnds (a : Wire J Word) :=
  via (decode B a.1) (ends (boxes B a.1)) a

omit [DecidableEq V] in
theorem tag (a : Wire J Word) (ha : a ∈ arcs B j) : a.1 = j := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_wires (boxes B j) j ha
  rfl

omit [DecidableEq V] in
theorem sameWire (a : Wire J Word) (ha : a ∈ arcs B j) :
    via (decode B j) (ends (boxes B j)) a = wireEnds B a := by
  unfold wireEnds
  rw [tag B j a ha]

omit [DecidableEq V] in
theorem both (a : Wire J Word) (ha : a ∈ arcs B j) :
    (wireEnds B a).1 ∈ B.nodes j ∧ (wireEnds B a).2 ∈ B.nodes j := by
  rw [← sameWire B j a ha]
  exact ⟨onto_mem _ (B.nonempty j) _,onto_mem _ (B.nonempty j) _⟩

variable [DecidableEq J]
theorem routerHere [DecidableEq E] (phys : E → V × V) :
    Router phys (wireEnds B) (hasNode B j) (arcs B j) b (2*T) (2*T) := by
  have hT := (chosenBox B j).limit
  have hs := (chosenBox B j).enough
  have hc := Nat.mul_le_mul_left 2 hT
  apply rewrite_router (sameWire B j)
  let g := encode (B.nodes j) (chosenBox B j).box.nodes
  apply project_router (decode B j) g _ (Nat.mul_le_mul_left 2 hT)
    hc (grid_router (boxes B j) j (via g phys))
  intro v hv
  obtain ⟨hx,hy⟩ := encode_spec (B.nonempty j) (chosenBox B j).box.distinct hs (of_decide_eq_true hv)
  refine ⟨?_,hy⟩
  simp only [here,decide_eq_true_eq]
  exact hx

theorem degreeHere (v : V) :
    load (wireEnds B) (arcs B j) v ≤ present (hasNode B j) v * (2*(T*(b+b))) := by
  by_cases hv : v ∈ B.nodes j
  · rw [show present (hasNode B j) v = 1 by simp [present,hasNode,hv], Nat.one_mul]
    have hs := (chosenBox B j).twice
    have hr : ∀ x, load (ends (boxes B j)) (arcs B j) x ≤ T*(b+b) := by
      intro x
      apply Nat.le_trans (degree (boxes B j) j x)
      have h := (chosenBox B j).limit
      unfold present
      split
      · rw [Nat.one_mul]
        exact Nat.mul_le_mul_right _ h
      · simp
    apply Nat.le_trans _ (project_degree (decode B j) v _ hr (multiplicity
      (B.nonempty j) (B.distinct j) (chosenBox B j).box.distinct hs v))
    · apply mono
      intro a ha
      unfold incident
      rw [sameWire B j a ha]
      exact Nat.le_refl _
    · intro a ha
      obtain ⟨i,hi,x,hx,c,hc,rfl⟩ := mem_wires (boxes B j) j ha
      exact ⟨hx,(boxes B j j).closed i hi x hx c hc⟩
  · calc
      _ ≤ mass (arcs B j) (fun _ => 0) := by
        apply mono
        intro a ha
        obtain ⟨hx,hy⟩ := both B j a ha
        have hn : (wireEnds B a).1 ≠ v := fun eq => hv (eq ▸ hx)
        have hm : (wireEnds B a).2 ≠ v := fun eq => hv (eq ▸ hy)
        simp [incident,hn,hm]
      _ ≤ _ := by simp [mconst]


variable [DecidableEq E] {phys : E → V × V} {G : List E} {js : List J}
  {q h W L C f m u : Nat}

structure PaddedPower (phys : E → V × V) (G : List E) (js : List J)
    (B : BoxList J V b T) (q h : Nat) : Prop where
  distinct : js.Nodup
  covers : ∀ e ∈ G, ∃ j ∈ js, inside (hasNode B j) (phys e) = true
  overlap : ∀ v, mass js (fun j => present (hasNode B j) v) ≤ q
  diameter : ∀ j ∈ js, ∀ x ∈ B.nodes j, ∀ y ∈ B.nodes j, AtMost phys G h (x,y)

theorem ofPower (geo : PaddedPower phys G js B q h) :
    Cover phys (wireEnds B) G js (fun z => hasNode B z) (arcs B) Prod.fst q
      (2*(T*(b+b))) h b (2*T) (2*T) := by
  refine ⟨geo.distinct,fun z _ => tag B z,uniqJoin geo.distinct Prod.fst
      (fun z => wires_unique (boxes B z) z) (tag B),geo.covers,?_,geo.overlap,
      fun z _ => degreeHere B z,fun z _ => routerHere B z phys⟩
  intro z hz a ha
  obtain ⟨hx,hy⟩ := both B z a ha
  exact geo.diameter z hz _ hx _ hy


end Pure56
