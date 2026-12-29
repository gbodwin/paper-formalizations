prelude
import Mixing
namespace LocalGraph
open JointCover Fabric Mixing
variable {n k b : Nat} {f : State n}

def width (b k : Nat) := 16*b*k+k
def bits (n : Nat) := 8*(n.log2+1)
def cap (n : Nat) := 400*bits n
def congestion (n : Nat) := 11*cap n/10
def mixer (w : Window n b k) (h : Rich f b k) :
    Bank id (graph f) (vs n) (tickets n k) 2 (4*width b k) :=
  ⟨by rw [ticket_count]; exact Nat.mul_pos (by have := w.low; omega) w.kp,
    Prod.fst,half h,fun x i _ => reach h x i,bank h⟩

theorem enough (w : Window n b k) :
    4*width b k*width b k + 4*width b k*width b k ≤ cap n*(tickets n k).length := by
  have e : width b k ≤ 17*b*k := by
    have h := Nat.le_mul_of_pos_left k w.bp
    unfold width
    rw [Nat.mul_assoc,Nat.mul_assoc]; omega
  have h : 2312 ≤ cap n*4 := by unfold cap bits; omega
  rw [ticket_count,← Nat.two_mul,← Nat.mul_assoc,← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (2*4) e) e)
  calc
    _ = 2312*(b*b)*(k*k) := by rw [show 2312 = 2*4*17*17 by decide]; ac_rfl
    _ ≤ cap n*4*(b*b)*(k*k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = cap n*(4*(b*b)*k*k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := w.low; omega))

theorem power (n : Nat) : n^8 < 2^(bits n) := by
  rw [bits,Nat.mul_comm 8,Nat.pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)

theorem cost (f : State n) : (graph f).length < 2^(bits n) := by
  have h : (graph f).length ≤ n*n := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (inventory n))
  apply Nat.lt_of_le_of_lt h (Nat.lt_of_le_of_lt _ (power n))
  by_cases hn : n = 0
  · simp [hn]
  · rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)

def Universal (f : State n) (L : Nat) :=
  ∀ (A : Type) [DecidableEq A] (virt : A → V n × V n) (D : List A), D.Nodup →
    Demand virt D L → ∃ p, Embeds virt id D (graph f) 4 (congestion n) p

theorem all_demands (w : Window n b k) (h : Rich f b k) : Universal f (width b k) := by
  intro A _ virt D nd' hd
  exact exists_route (mixer w h) mem nd' hd (enough w) (by unfold cap bits; omega)
    (Nat.le_refl _) (cost f)

theorem router {L : Nat} (h : Universal f L) {A : Type} [DecidableEq A]
    (phys : A → V n × V n) : Router phys id (fun _ => true) (graph f) L 4 (congestion n) := by
  intro D _ hd
  let ends := fun a : A × Nat => phys a.1
  have hn : D.zipIdx.Nodup := by
    have hi : (D.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact List.Pairwise.imp (fun _eq h => _eq (congrArg Prod.snd h)) (List.pairwise_map.mp hi)
  have hl : Demand ends D.zipIdx L := by
    intro t v
    have aux : mass D.zipIdx (fun a => incident phys v a.1) ≤ L := by
      rw [← mapMass D.zipIdx Prod.fst (incident phys v),List.zipIdx_map_fst]
      exact hd v
    apply Nat.le_trans _ aux
    apply mono
    intro a _
    cases t <;> simp [ends,hit,incident] <;> split <;> simp_all
  obtain ⟨p,hp⟩ := h _ ends D.zipIdx hn hl
  refine ⟨D.zipIdx.map (fun a => (a.1,p a)),?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hp.1 b hb
  · intro e
    rw [mapMass]
    have eq := mapMass D.zipIdx Prod.fst (hit e)
    rw [List.zipIdx_map_fst] at eq
    exact Nat.le_of_eq eq
  · intro e
    rw [used,List.flatMap_map]
    exact hp.2 e
end LocalGraph
