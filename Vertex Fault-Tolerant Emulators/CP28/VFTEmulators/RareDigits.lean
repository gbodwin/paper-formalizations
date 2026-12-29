import VFTEmulators.StreamLaw
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k n : ℕ}
local notation "N" => Fintype.card V

def wide (n d : ℕ) (i : Fin k) (m : ℕ) (x : Fin (alphabet n k d)) :=
  let a := grid (d^i.val) (cells n k) (depth n k) m
  let top := x.val / bottom d k (depth n k)
  a ≤ top ∧ top < a + 3^depth n k

def windows (n d : ℕ) (i : Fin k) :=
  (range (2^depth n k)).biUnion fun m =>
    (univ : Finset (Fin (alphabet n k d))).filter (wide n d i m)

theorem short_windows (n : ℕ) (hd : 0 < d) (i : Fin k) :
    (windows n d i).card ≤ 2^depth n k * (3^depth n k * bottom d k (depth n k)) := by
  let t := depth n k
  let R := bottom d k t
  have pos : 0 < R := by unfold R bottom;positivity
  unfold windows
  apply card_biUnion_le.trans
  conv_rhs => rw [← card_range (2^depth n k),← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro m _
  let a := grid (d^i.val) (cells n k) t m
  let E := univ.filter (wide n d i m)
  let shift := fun x : Fin (alphabet n k d) => x.val - a*R
  have both (x) (m : x ∈ E) : a*R ≤ x.val ∧ x.val < a*R + 3^t*R := by
    obtain ⟨_,lo,hi⟩ := mem_filter.mp m
    have l := (Nat.le_div_iff_mul_le pos).mp lo
    have r := (Nat.div_lt_iff_lt_mul pos).mp hi
    rw [add_mul] at r
    exact ⟨l,r⟩
  have sub : E.image shift ⊆ range (3^t*R) := by
    intro y hy
    obtain ⟨x,m,rfl⟩ := mem_image.mp hy
    obtain ⟨l,r⟩ := both _ m
    apply mem_range.mpr
    unfold shift
    omega
  have inj : Set.InjOn shift ↑E := by
    intro x hx y hy eq
    have l := (both _ hx).1
    have r := (both _ hy).1
    apply Fin.ext; unfold shift at eq;omega
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans_eq (card_range _))

def delay (V : Type) [DecidableEq V] [Fintype V] (k d : ℕ) :=
  (univ : Finset (Group V k)).biUnion fun g =>
    (univ : Finset (Seed V k (alphabet (Fintype.card V) k d))).filter
      fun z => z g ∈ windows (Fintype.card V) d g.2.2

theorem fast_path (z : Seed V k (alphabet N k d)) (free : z ∉ delay V k d)
    (g : Group V k) (m : ℕ) (hm : m < 2^depth N k) : ¬ wide N d g.2.2 m (z g) :=
  fun hit => free (mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨mem_univ _,
    mem_biUnion.mpr ⟨m,mem_range.mpr hm,mem_filter.mpr ⟨mem_univ _,hit⟩⟩⟩⟩)

theorem delay_rate (hk : k ≤ N) (hd : 0 < d) :
    let Ω := Seed V k (alphabet N k d)
    ((N+1)^7 * (2^depth N k)^3)*(delay V k d).card ≤ Fintype.card Ω := by
  intro Ω
  let R := bottom d k (depth N k)
  let M := 2^depth N k
  let L := 3^depth N k
  let Q := alphabet N k d
  have pos : 0 < Q := by unfold Q alphabet cells bottom;positivity
  let : NeZero Q := ⟨pos.ne'⟩
  let pool := fun g : Group V k =>
    (univ : Finset Ω).filter fun z => z g ∈ windows N d g.2.2
  have each (g : Group V k) : Q * (pool g).card ≤ Fintype.card Ω * (M*(L*R)) := by
    let S := windows N d g.2.2
    have eq := marginal (fun x => ind (x ∈ S)) (fun z : Ω => z g)
      (fun z x => Function.update z g x) (by intros;simp) (by intros;simp)
    rw [avg_event,avg_event,Fintype.card_fin,div_eq_div_iff (by positivity) (by positivity)] at eq
    have h : (pool g).card * Q = (univ.filter (fun x => x ∈ S)).card * Fintype.card Ω := by
      exact_mod_cast eq
    rw [mul_comm,h,mul_comm]
    apply Nat.mul_le_mul_left
    exact (card_le_card (show univ.filter (fun x => x ∈ S) ⊆ S from
      fun _ m => (mem_filter.mp m).2)).trans (short_windows N hd _)
  have sum : Q * (delay V k d).card ≤ groups N k * (Fintype.card Ω * (M*(L*R))) := by
    apply (Nat.mul_le_mul_left Q card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum (s := univ) (fun g _ => each g)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (groupNum V k)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = ((N+1)^7*M^3)*(Q*(delay V k d).card) := by rw [mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ sum
    _ = (groups N k * (N+1)^7 * (L*M^4))*R * Fintype.card Ω := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R (capacity hk))
end
end VFTEmulators.Stream
