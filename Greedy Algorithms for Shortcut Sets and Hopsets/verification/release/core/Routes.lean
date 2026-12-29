import Cache

namespace ShortcutRAM.Cache
open E Cmd
variable {c : Config} {m : Mem} {src y i u v j k z : Nat}

def starts (c : Config) (m : Mem) (y : Nat) := (0 <ₛ color (lit y)).eval c m
def edgeCost (c : Config) (m : Mem) (u v : Nat) := (charge (lit u) (lit v)).eval c m
def via (c : Config) (m : Mem) (src u v : Nat) :=
  (admitted (lit src) (lit u) (lit v)).eval c m ≠ 0

/-- Paths through the fixed source's filter, independent of loop order or memory writes. -/
inductive Route (c : Config) (m : Mem) (src y : Nat) : Nat → Nat → Prop
  | atStart : Route c m src y y (starts c m y)
  | next {u v z : Nat} : Route c m src y u z → v < c.n → via c m src u v →
      Route c m src y v (z+edgeCost c m u v)

structure Indexing (c : Config) (m : Mem) (src : Nat) (rank : Nat → Nat) : Prop where
  inside : WellIndexed c m
  bound : ∀ v < c.n, rank v < c.n
  inverse : ∀ v < c.n, order c m (rank v) = v
  strict : ∀ u < c.n, ∀ v < c.n, via c m src u v → rank u < rank v

theorem start_le (h : Room c) (m : Mem) (y : Nat) : starts c m y ≤ 1 := by
  unfold starts
  rw [E.eval]
  simp only [Op.apply]
  split
  · rw [h.fits (x:=1) (by omega)]; omega
  · rw [h.fits (x:=0) (by omega)]; omega

theorem cost_le (h : Room c) (m : Mem) (u v : Nat) : edgeCost c m u v ≤ 1 := by
  have b := start_le h m v
  unfold starts at b
  unfold edgeCost charge
  rw [evalsub,word_eq]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (Nat.sub_le _ _) b)

theorem relax_eq (h : Room c) (p : Nat → Nat) (hp : ∀ j < c.n, p j ≤ c.n+1)
    (hi : order c m i < c.n) (hv : v < c.n) (src j : Nat) :
    relaxRow c m src i v p j =
      if (admitted (lit src) (lit (order c m i)) (lit v)).eval c m = 0 then p j
      else if v = j then min (p v) (p (order c m i)+edgeCost c m (order c m i) v) else p j := by
  have := hp _ hi
  have := hp _ hv
  have := cost_le h m (order c m i) v
  unfold edgeCost at *
  unfold relaxRow
  dsimp only
  rw [h.fits (by omega : p (order c m i)+(charge (lit (order c m i)) (lit v)).eval c m ≤
    _ + 4*c.n*c.n*c.n),h.fits (by omega : min (p v)
      (p (order c m i)+(charge (lit (order c m i)) (lit v)).eval c m) ≤ _ + 4*c.n*c.n*c.n)]

theorem attained (h : Room c) (ho : WellIndexed c m) (src y : Nat)
    (k : Nat) (hk : k ≤ c.n*c.n) (j : Nat) (hj : j < c.n) :
    sweep c m src y k j ≤ c.n+1 ∧
    (sweep c m src y k j ≤ c.n → Route c m src y j (sweep c m src y k j)) := by
  induction k generalizing j with
  | zero =>
    rw [sweep,initialRow]
    split
    · rename_i e; subst j
      exact ⟨Nat.le_trans (start_le h m y) (by omega),fun _ => .atStart⟩
    · exact ⟨Nat.le_refl _, fun he => by omega⟩
  | succ k ih =>
    have hp : 0 < c.n := by omega
    have hi := ho (k/c.n) ((Nat.div_lt_iff_lt_mul hp).mpr hk)
    have hv := Nat.mod_lt k hp
    have ih' := ih (by omega)
    rw [sweep,relax_eq h _ (fun j hj => (ih' j hj).1) hi hv]
    split
    · exact ih' j hj
    rename_i he
    split
    · rename_i e; subst j
      have hu := ih' _ hi
      have hv' := ih' _ hv
      by_cases le : sweep c m src y k (k%c.n) ≤
          sweep c m src y k (order c m (k/c.n))+edgeCost c m (order c m (k/c.n)) (k%c.n)
      · rw [Nat.min_eq_left le]; exact hv'
      · rw [Nat.min_eq_right (by omega)]
        exact ⟨by omega,fun ht => .next (hu.2 (by omega)) hv he⟩
    exact ih' j hj

theorem decreasing (h : Room c) (ho : WellIndexed c m) (src y : Nat) (hj : j < c.n)
    (hle : i ≤ k) (hk : k ≤ c.n*c.n) : sweep c m src y k j ≤ sweep c m src y i j := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have hp : 0 < c.n := by omega
    have hi := ho (k/c.n) ((Nat.div_lt_iff_lt_mul hp).mpr hk)
    have hv := Nat.mod_lt k hp
    apply Nat.le_trans _ (ih (by omega))
    rw [sweep,relax_eq h _ (fun j hj => (attained h ho src y k (by omega) j hj).1) hi hv]
    split
    · exact Nat.le_refl _
    split
    · rename_i e; subst j; exact Nat.min_le_left _ _
    exact Nat.le_refl _

theorem Route.end_lt (r : Route c m src y v z) (hy : y < c.n) : v < c.n := by
  cases r with
  | atStart => exact hy
  | next _ hb _ => exact hb

theorem cheapest (h : Room c) {rank : Nat → Nat} (ho : Indexing c m src rank)
    (hy : y < c.n) (r : Route c m src y v z) :
    sweep c m src y (rank v*c.n) v ≤ z ∧ z ≤ rank v+1 := by
  induction r with
  | atStart =>
    have h0 := decreasing h ho.inside src y hy (Nat.zero_le (rank y*c.n))
      (Nat.mul_le_mul_right c.n (Nat.le_of_lt (ho.bound y hy)))
    rw [sweep,initialRow,ite_eq_left rfl] at h0
    exact ⟨h0,Nat.le_trans (start_le h m y) (by omega)⟩
  | @next u v z prev hv he ih =>
    have hu := prev.end_lt hy
    have ha := ho.strict u hu v hv he
    have hru := ho.bound u hu
    have hrv := ho.bound v hv
    have htop := Nat.mul_le_mul_right c.n ha
    rw [Nat.succ_mul] at htop
    have hh := packed hru hv
    have hx := decreasing h ho.inside src y hu (Nat.le_add_right (rank u*c.n) v)
      (Nat.le_of_lt hh)
    have hl := decreasing h ho.inside src y hv
      (show rank u*c.n+v+1 ≤ rank v*c.n by omega) (Nat.mul_le_mul_right c.n (Nat.le_of_lt hrv))
    have hb := attained h ho.inside src y (rank u*c.n+v) (Nat.le_of_lt hh)
    rw [sweep_step hru hv,relax_eq h _ (fun j hj => (hb j hj).1) (ho.inside _ hru) hv,
      ho.inverse _ hu,ite_eq_right he,ite_eq_left rfl] at hl
    have := cost_le h m u v
    omega

/-- Exact minimum in the admitted graph, with n+1 exactly for unreachable cells. -/
theorem exact_price (h : Room c) {rank : Nat → Nat} (ho : Indexing c m src rank)
    (hs : src < c.n) (hy : y < c.n) (hv : v < c.n) :
    let d := read c (act c tabulate m) src y v
    (∀ z, Route c m src y v z → d ≤ z) ∧
    (Route c m src y v d ∨ (d = c.n+1 ∧ ∀ z, ¬Route c m src y v z)) := by
  dsimp only
  rw [tabulated h ho.inside src hs y hy v hv]
  have le (z : Nat) (hr : Route c m src y v z) := cheapest h ho hy hr
  have hh := ho.bound v hv
  have hua := decreasing h ho.inside src y hv
    (Nat.mul_le_mul_right c.n (Nat.le_of_lt hh)) (Nat.le_refl _)
  refine ⟨fun z hr => Nat.le_trans hua (le z hr).1,?_⟩
  have ha := attained h ho.inside src y (c.n*c.n) (Nat.le_refl _) v hv
  by_cases has : sweep c m src y (c.n*c.n) v ≤ c.n
  · exact .inl (ha.2 has)
  · exact .inr ⟨by omega,fun z hr => by have := le z hr; omega⟩
end ShortcutRAM.Cache
