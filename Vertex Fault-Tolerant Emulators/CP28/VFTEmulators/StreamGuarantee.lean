import VFTEmulators.BitGrid
namespace VFTEmulators.Stream
open Finset Live Length VFTEmulators.Inter
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f d Q : ℕ}
local notation "N" => Fintype.card V

def GoodSize (n f k d m : ℕ) := m ≤ Inter.cap n k d ∧ Inter.Rate n (2*k*f) k m

def speed (n f k : ℕ) := choice n (2*k*f) k

theorem speed_pos (n : ℕ) (hf : 0 < f) (pk : 0 < k) : 0 < speed n f k :=
  positiveChoice n pk (show 0 < 2*k*f by positivity)

theorem raw_rare (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let D := speed N f k
    avg (fun t : Length.Tape V D k =>
      ind (¬ GoodSize N f k D (scan X f (raw (32*k*D) t)).card)) ≤ 1 / ((N:ℚ)+1)^7 := by
  intro D
  have hd : 0 < D := speed_pos N hf pk
  let : Nonempty (Length.Tape V D k) := ⟨fun _ _ => ⟨0,pow_pos hd _⟩⟩
  obtain ⟨E,small,_,size⟩ := section_four X hf pk hk
  let B := fun t : Length.Tape V D k => ¬ GoodSize N f k D (scan X f (raw (32*k*D) t)).card
  have sub : univ.filter B ⊆ E := by
    intro t m
    by_contra no
    apply (mem_filter.mp m).2
    rw [raw_eq X f _ hd]
    exact size t no
  rw [avg_event,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left ((N+1)^7) (card_le_card sub)).trans small

theorem binary_guarantee (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let D := speed N f k
    let Ω := Seed V k (cells N k)
    let out := fun z : Ω => scan X f (quick (32*k*D) (binary N D k) z)
    (∀ z : Ω, Emulator X.G (out z) (undirected X.W) f (2*k-1)) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ 2*Fintype.card Ω ∧
      ∀ z ∉ E, GoodSize N f k D (out z).card := by
  intro D Ω out
  have hd : 0 < D := speed_pos N hf pk
  have hq : 0 < cells N k := by unfold cells;positivity
  let : NeZero (cells N k) := ⟨hq.ne'⟩
  let bad := fun G : Graph V => ¬GoodSize N f k D G.card
  let E := univ.filter (fun z : Ω => bad (out z))
  refine ⟨fun _ => safe X f _ pk,E,?_,fun z hz => by_contra fun h =>
    hz (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have bound : avg (fun z : Ω => ind (bad (out z))) ≤ 2/((N:ℚ)+1)^7 := by
    refine (transfer X f (32*k*D) hd hq (binary_close N k hd)
      (by unfold dust;positivity) bad).trans ?_
    apply (add_le_add (raw_rare X hf pk hk) (tiny hk)).trans_eq
    rw [← add_div];norm_num
  rw [avg_event,div_le_div_iff₀ (by positivity) (by positivity),mul_comm] at bound
  exact_mod_cast bound
end
end VFTEmulators.Stream
