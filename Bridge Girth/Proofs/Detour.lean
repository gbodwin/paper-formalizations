import Transfer
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {r : P} {k c m : Nat}

/-- Like the unordered exclusion, but permits repeated nonriver labels. -/
def NoBypass (E : Edge P V) (k : Nat) :=
  ∀ l, l < k → HasWalk E All l → False

theorem noBypassOfGap (o : Orders E) (free : Free E All k)
    (gap : Gap E c) (lin : Linear E) (cut : k ≤ c+4) : NoBypass E k := by
  intro l hl walk
  obtain ⟨m,hm,⟨r,v,e,z⟩,s⟩ := walk.shortest
  refine free (by omega : m+1 ≤ k) ⟨z,z.simple o s,?_⟩
  intro i j lt hj eq
  obtain ⟨back,bound⟩ := z.repeatBound o s gap lt hj eq
  have extra := z.exteriorAll o lin free s (by omega) lt hj back
  omega

/-- A cut of a path between the demand endpoints. Each allowed step of
the path itself must end on the left or begin on the right. -/
theorem detour {v : Nat → V} {e : Nat → P} {L R : V → Prop}
    (o : Orders E) (safe : NoBypass E k)
    (order : ∀ x y, L x → R y → E r x y)
    (src : L (v 0)) (dst : R (v m))
    (step : ∀ i, i < m → E (e i) (v i) (v (i+1)))
    (cut : ∀ i, i < m → e i = r → L (v (i+1)) ∨ R (v i)) : k ≤ m := by
  by_cases short : m < k
  · exfalso
    have done : ∀ i b, b ≤ i → i ≤ m → L (v b) → R (v i) →
        (∀ j, b ≤ j → j < i → e j ≠ r) → False := by
      intro i b le hi left right clean
      have edge := order _ _ left right
      have ne : b ≠ i := by intro h; subst b; exact o.irr edge
      refine safe (i-b) (by omega) ⟨r,fun j => v (b+j),fun j => e (b+j),by omega,?_,
        fun j hj => step (b+j) (by omega),fun _ _ => trivial,fun j hj => clean _ (by omega) (by omega)⟩
      simpa [show b + (i-b) = i by omega] using edge
    have scan : ∀ i, i ≤ m → ∃ b, b ≤ i ∧ L (v b) ∧
        ∀ j, b ≤ j → j < i → e j ≠ r := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨0,Nat.le_refl _,src,fun j _ h => by omega⟩
      | succ i ih =>
        intro hi
        obtain ⟨b,hb,left,clean⟩ := ih (by omega)
        by_cases h : e i = r
        · rcases cut i hi h with a|a
          · exact ⟨i+1,Nat.le_refl _,a,fun j x y => by omega⟩
          exact False.elim (done i b hb (by omega) left a clean)
        refine ⟨b,by omega,left,?_⟩
        intro j hj h'
        by_cases same : j = i
        · subst j; exact h
        exact clean j hj (by omega)
    obtain ⟨b,hb,left,clean⟩ := scan m (Nat.le_refl _)
    exact done m b hb (Nat.le_refl _) left dst clean
  omega

def Crossing (E : Edge P V) (r : P) (a d : V × V) : Prop :=
  ∃ L R : V → Prop, L d.1 ∧ R d.2 ∧ (∀ x y, L x → R y → E r x y) ∧
    ∀ x y, E r x y → (¬ ∃ z, E r x z ∧ E r z y) → (x,y) ≠ a → L y ∨ R x

def NextEdge (E : Edge P V) (r : P) (x y : V) : Prop :=
  E r x y ∧ ¬ ∃ z, E r x z ∧ E r z y

/-- H may omit arbitrary other edges. The route bound is in unweighted hops.
p is the original path budget, T is the original total number of incidences. -/
theorem forceEdges {T p : Nat} {targets demands H : List (V × V)} {len : V × V → Nat}
    (o : Orders E) (safe : NoBypass E k) (pk : 0 < k)
    (nd : targets.Nodup)
    (assign : ∀ a ∈ targets, ∃ d ∈ demands, ∃ r, Crossing E r a d)
    (short : ∀ d ∈ demands, 2*p*len d < T)
    (route : ∀ d ∈ demands, ∃ (m : Nat) (v : Nat → V) (e : Nat → P),
      v 0 = d.1 ∧ v m = d.2 ∧ T*m ≤ 2*p*k*len d ∧
      ∀ i, i < m → (v i,v (i+1)) ∈ H ∧ NextEdge E (e i) (v i) (v (i+1))) :
    targets.length ≤ H.length := by
  apply cardMap (f := id) nd H _ (fun _ _ _ _ h => h)
  intro a ha
  change a ∈ H
  apply Classical.byContradiction
  intro absent
  obtain ⟨d,hd,r,L,R,s,t,order,cut⟩ := assign a ha
  obtain ⟨m,v,e,f,g,cost,walk⟩ := route d hd
  rw [← f] at s
  rw [← g] at t
  have low : k ≤ m := by
    apply detour (e := e) o safe order s t (fun i hi => (walk i hi).2.1)
    intro i hi eq
    obtain ⟨mem,next⟩ := walk i hi
    rw [eq] at next
    exact cut _ _ next.1 next.2 (fun h => absent (h ▸ mem))
  have high := Nat.mul_lt_mul_of_pos_right (short d hd) pk
  rw [Nat.mul_right_comm] at high
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left T low) cost) high

open Example in
theorem bypassExample :
    let E := old 1 4 6
    Linear E ∧ (∀ k, Free E All k) ∧ NextEdge E 6 0 6 ∧
    (∀ i, i < 6 → NextEdge E (parent 1 4 i) i (i+1) ∧ (i,i+1) ≠ (0,6)) ∧
    ¬ NoBypass E 7 := by
  obtain ⟨_,lin,_,free,_⟩ := unorderedSharp 2 (by decide)
  have chain : ∀ i, i < 6 → NextEdge (old 1 4 6) (parent 1 4 i) i (i+1) ∧
      (i,i+1) ≠ (0,6) := by
    intro i hi
    refine ⟨⟨?_,?_⟩,fun h => by obtain ⟨a,b⟩ := Prod.mk.inj h; omega⟩
    · unfold old parent; split <;> omega
    · rintro ⟨z,a,b⟩
      unfold old parent at a b
      split at a <;> split at b <;> omega
  refine ⟨lin,free,⟨?_,?_⟩,chain,?_⟩
  · exact .inl ⟨rfl,rfl,rfl⟩
  · rintro ⟨z,a,b⟩
    change old 1 4 6 6 0 z at a
    change old 1 4 6 6 z 6 at b
    unfold old at a b; omega
  · intro h
    refine h 6 (by decide) ⟨6,id,parent 1 4,by decide,.inl ⟨rfl,rfl,rfl⟩,
      fun i hi => (chain i hi).1.1,fun _ _ => trivial,?_⟩
    intro i hi; unfold parent; split <;> omega
end Bridge.Clean
