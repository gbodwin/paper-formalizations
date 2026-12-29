import ReachabilityPreservers.LayerWidth

namespace ReachabilityPreservers.Network.Direct
open Finset Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

def weight (G Q : Graph V) (p : Edge V) := if p ∈ G ∩ Q then Q.card else 0
def take (p : Edge V) (i : ℕ) := if i=0 then p.1 else p.2

def send (G Q : Graph V) : LP V :=
  let w := weight G Q
  ⟨2*(G ∩ Q).card,w,w,fun p i => point (take p i) (w p),
    fun p i => point (take p i,p.2) (w p)⟩

omit [Fintype V] in
theorem total_on {A : Graph V} (m : G ∩ Q ⊆ A) :
    ∑ e ∈ A, weight G Q e = (G ∩ Q).card * Q.card := by
  simp only [weight,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr m,
    sum_const]
  simp

omit [Fintype V] in
theorem cost (G Q : Graph V) : (send G Q).cost G = (G ∩ Q).card * Q.card :=
  total_on inter_subset_left

theorem step (G Q : Graph V) (p : Edge V) (i : ℕ) :
    Transit G ((send G Q).pos p i) ((send G Q).pos p (i+1)) ((send G Q).flux p i) := by
  constructor
  · intro u
    by_cases a : u = take p i
    · simp [send,point,a]
    simp [send,point,a]
  · intro v
    by_cases a : v=p.2
    · simp [send,point,a,take]
    simp [send,point,a,take]
  intro u v h
  simp only [send,point,weight] at h
  split at h
  next e =>
    rw [Prod.mk.injEq] at e
    rw [e.1,e.2]
    unfold take
    split
    · split at h
      next m => exact Or.inr (mem_inter.mp m).1
      omega
    exact Or.inl rfl
  omega

omit [Fintype V] in
theorem load (G Q : Graph V) (p e : Edge V) (ne : e.1 ≠ e.2) (d : ℕ) :
    ∑ i ∈ range d, (send G Q).flux p i e ≤ (send G Q).cap e := by
  have h (i : ℕ) : (send G Q).flux p i e ≤ if i=0 then weight G Q e else 0 := by
    by_cases a : i=0
    · by_cases b : e=p
      · simp [send,point,take,a,b]
      simp [send,point,take,a,b]
    have b : e ≠ (p.2,p.2) := fun u => ne (by rw [u])
    simp [send,point,take,a,b]
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_ite_eq']
  split
  · exact le_rfl
  exact Nat.zero_le _

def good (G Q : Graph V) (d : ℕ) : Bool :=
  decide (0 < d ∧ 0 < Q.card ∧ Q.card ≤ 2*(G ∩ Q).card ∧
    ∀ p ∈ Q, p.1 ≠ p.2 ∧ ∀ q ∈ Q, p.1 = q.1 → p=q)

theorem feasible (h : good G Q d = true) : (send G Q).Feasible G Q d := by
  rw [good,decide_eq_true_eq] at h
  obtain ⟨p,a,b,_⟩ := h
  constructor
  · exact a.trans_le b
  · change Q.card*(2*(G ∩ Q).card) ≤ 2*∑ q ∈ Q, weight G Q q
    rw [total_on inter_subset_right]
    exact le_of_eq (by ring)
  intro q _
  refine ⟨?_,rfl,?_,fun i _ => step _ _ _ _,fun e _ m => load _ _ _ _ m _⟩
  · change weight G Q q ≤ _
    unfold weight
    split
    · exact b
    exact Nat.zero_le _
  simp [send,take,p.ne']
end ReachabilityPreservers.Network.Direct
