import ExactCone
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

def fuller : Rows Nat Nat :=
  twin 24 ++ ((List.range 9).map fun i => (i+2,0))

theorem more (k : Nat) : Feasible true 24 11 k 57 := by
  have eq : ∀ i x, inc fuller i x ↔ (i<2 ∧ x<24) ∨ (2≤i ∧ i<11 ∧ x=0) := by
    intro i x
    change (i,x) ∈ fuller ↔ _
    rw [fuller,List.mem_append]
    change inc (twin 24) i x ∨ _ ↔ _
    rw [inTwin,List.mem_map]
    simp only [List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (h|⟨j,a,b,c⟩)
      · exact .inl h
      exact .inr (by omega)
    rintro (h|h)
    · exact .inl h
    exact .inr ⟨i-2,by omega⟩
  refine ⟨Nat,Nat,opposed 24,(· < ·),fuller,List.range 11,List.range 24,
    Thick.natStrict,?_,opposedFree _,List.length_range,List.length_range,by decide⟩
  refine ⟨⟨?_,?_,?_,?_⟩,by decide,List.nodup_range,List.nodup_range,?_,?_⟩
  · unfold opposed; intros; omega
  · unfold opposed; intros; omega
  · simp only [eq,opposed]; intros; omega
  · simp only [eq,opposed]; intros; omega
  · rintro ⟨r,x⟩ m
    have := (eq _ _).mp m
    exact List.mem_range.mpr (show r<11 by omega)
  rintro ⟨r,x⟩ m
  have := (eq _ _).mp m
  exact List.mem_range.mpr (show x<24 by omega)

theorem notOptimizer : ¬ InfiniteMax true 24 11 48 :=
  fun h => Nat.not_le.mpr (by decide : 48 < 57) (h.2 _ (more 11))

theorem sparse (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 2 ≤ n) {h u : Nat} (pm : 0<m) (gap : h<(m*m*u)^m)
    (ph : 0<h) (pb : 0<m*u) (room : n ≤ (m*u)^h) (fit : u*(p*p) ≤ n) :
    T ≤ 16*m*H*p := by
  by_cases hp : 2 ≤ p
  · exact exactRange sys eh hn hp pm gap ph pb room fit
  have bound := sys.area
  have b := base eh
  have pos := nonzero eh hn
  have s : n ≤ 3*H := by
    have h := Nat.mul_le_mul_left (H+1) (show p+2 ≤ 3 by omega)
    omega
  have c := Nat.mul_le_mul_right H (show 3 ≤ 16*m by omega)
  rw [Nat.mul_comm p] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.le_trans s c))

theorem dense (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 2 ≤ n) {C : Nat} (fit : n*n ≤ C*C*p) :
    T ≤ (1+2*C)*H*p := by
  have hp := nonzero eh hn
  have a : T*T ≤ p*(T+2*(n*n)) := by
    obtain ⟨_,_,_,_,_,_,_,o,D,g,rfl,rfl,rfl⟩ := sys
    exact Nat.le_trans (Time.Nest.sumCol D.nd D.labels D.row)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (rowCap D (o := true) o (uncap D g 2) (Nat.le_refl _)) _))
  rw [Nat.mul_add] at a
  have b : p*(2*(n*n)) ≤ (2*C*p)*(2*C*p) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit))
    rw [show (2*C*p)*(2*C*p) = 2*(p*(2*(C*C*p))) by ac_rfl]
    omega
  have cap := Time.Nest.root (Nat.le_trans a (Nat.add_le_add_left b _))
  have u := Nat.mul_le_mul_left (1+2*C) hp
  rw [Nat.mul_one] at u
  exact Nat.le_trans cap (Nat.le_trans (Nat.le_of_eq
    (show p+2*C*p = (1+2*C)*p by rw [Nat.add_mul,Nat.one_mul])) (Nat.mul_le_mul_right _ u))

end Bridge.Clean.Hop.Cone
