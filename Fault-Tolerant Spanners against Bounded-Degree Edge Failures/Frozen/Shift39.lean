prelude
import PathUnion
namespace Shift39
open JointCover Grid Fabric
abbrev Link := Nat × Nat
def links (m b : Nat) := (List.range m).flatMap fun x => (List.range b).map (Prod.mk x)
def arc (m b : Nat) (a : Link) := (a.1,(b*a.1+a.2)%m)
def rel (m b t : Nat) (x y : Nat) := x < m ∧ y < m ∧ b^t*x % m = b^t*y % m
variable {b m t x y c : Nat}
theorem valid (a : Link) : a ∈ links m b ↔ a.1 < m ∧ a.2 < b := by
  cases a; simp [links]
theorem unique (m b : Nat) : (links m b).Nodup := by
  refine uniqJoin List.nodup_range Prod.fst (fun x => uniqMap List.nodup_range ?_) ?_
  · intro _ _ h; exact (Prod.mk.inj h).2
  · intro x a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
theorem size (m b : Nat) : (links m b).length = m*b := by
  rw [links,List.length_flatMap]
  simp only [List.length_map,List.length_range]
  simpa [mass] using mconst (List.range m) b

theorem incoming (m b y : Nat) :
    mass (links m b) (fun a => hit y (arc m b a).2) ≤ b := by
  apply fiber_bound (unique _ _) (fun z => ((y+m*z)/b,(y+m*z)%b))
  · intro a _;unfold hit; split <;> decide
  rintro ⟨x,c⟩ h he
  have eq : (b*x+c)%m = y := by
    by_cases h' : (b*x+c)%m = y
    · exact h'
    · exact False.elim (he (ite_eq_right h'))
  subst y
  have ⟨hx,hc⟩ : x < m ∧ c < b := (valid _).mp h
  refine ⟨(b*x+c)/m,Nat.div_lt_of_lt_mul ?_,?_⟩
  · rw [Nat.mul_comm m]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left b hx)
    rw [Nat.mul_succ];exact Nat.add_lt_add_left hc _
  · rw [Nat.mod_add_div,Nat.mul_add_mod,Nat.mod_eq_of_lt hc,Nat.add_comm,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hc,Nat.zero_add]

theorem degree (m b x : Nat) : load (arc m b) (links m b) x ≤ b+b := by
  have out : mass (links m b) (fun a => hit x (arc m b a).1) ≤ b := by
    apply fiber_bound (unique _ _) (Prod.mk x)
    · intro a _;unfold hit; split <;> decide
    rintro ⟨v,c⟩ h hn
    have eq : v = x := by
      by_cases he : v=x
      · exact he
      · exact False.elim (hn (ite_eq_right he))
    exact ⟨c,((valid _).mp h).2,by rw [eq]⟩
  apply Nat.le_trans _ (Nat.add_le_add out (incoming m b x))
  rw [← mplus]; apply mono
  intro a _
  unfold incident hit
  split <;> split <;> split <;> simp_all

theorem progress (h : rel m b (t+1) x y) (c : Nat) :
    rel m b t (arc m b (x,c)).2 (arc m b (y,c)).2 := by
  have hm := Nat.lt_of_le_of_lt (Nat.zero_le x) h.1
  refine ⟨Nat.mod_lt _ hm,Nat.mod_lt _ hm,?_⟩
  simp only [arc,Nat.mul_mod_mod,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ]
  rw [Nat.add_mod,Nat.add_mod (b^(t+1)*y),h.2.2]

def stage (m b t : Nat) :
    Stage (arc m b) (links m b) (rel m b (t+1)) (rel m b t) b where
  colors := List.range b
  port := Prod.mk
  edges := links m b
  size := List.length_range
  subset := fun _ h => h
  distinct := fun _ => uniqMap List.nodup_range fun _ _ h => (Prod.mk.inj h).2
  palette := rfl
  inject := fun _ _ _ h => (Prod.mk.inj h).2
  source := fun _ _ => rfl
  endpoints := fun _ _ h _ hc =>
    ⟨(valid _).mpr ⟨h.1,List.mem_range.mp hc⟩,(valid _).mpr ⟨h.2.1,List.mem_range.mp hc⟩,
      progress h _⟩
  incoming := incoming m b

theorem network (m b t : Nat) : Network (arc m b) (links m b) b (rel m b t) t := by
  induction t with
  | zero =>
    exact .done fun x y h => by simpa [Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h.2.1] using h.2.2
  | succ t ih => exact .more (stage m b t) ih

theorem route (hd : m ∣ b^t) {A : Type} [DecidableEq A] (g : A → Nat × Nat) :
    Router g (arc m b) (fun x => decide (x < m)) (links m b) b (2*t) (2*t) := by
  apply to_router (network m b t)
  intro x y hx hy
  exact ⟨of_decide_eq_true hx,of_decide_eq_true hy,
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hd _)).trans
     (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hd _)).symm⟩
end Shift39
