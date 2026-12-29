import VFTEmulators.Counting
import Mathlib.Data.Fintype.Sigma
namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def incidentList (h : List (Sym2 V)) (x : V) := h.filter fun a => decide (x ∈ a)

theorem degree_sum (h : List (Sym2 V)) (nd : h.Nodup) :
    ∑ x : V, (incidentList h x).length ≤ 2*h.toFinset.card := by
  let ends := fun e : Sym2 V => ({(orientation e).1,(orientation e).2} : Finset V)
  have eq : ∀ x : V, (incidentList h x).length = (h.toFinset.filter fun a => x ∈ ends a).card := by
    intro x
    unfold incidentList
    rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
    apply congrArg Finset.card
    apply filter_congr
    intro e _
    rw [decide_eq_true_eq]
    unfold ends
    conv => lhs; rw [← orient_eq e]
    simp [Sym2.mem_iff]
  simp_rw [eq]
  rw [event_count h.toFinset ends]
  have low : ∀ e ∈ h.toFinset, (ends e).card ≤ 2 :=
    fun _ _ => (card_insert_le ..).trans (by simp)
  simpa [mul_comm] using sum_le_sum low

/-- Include one empty bucket when the degree is divisible by b. -/
abbrev BucketV (b : ℕ) (h : List (Sym2 V)) :=
  Σ x : V, Fin ((incidentList h x).length/b+1)

theorem bucket_bound (b : ℕ) (h : List (Sym2 V)) (nd : h.Nodup) :
    b*Fintype.card (BucketV b h) ≤ 2*h.toFinset.card + b*Fintype.card V := by
  simp only [BucketV,Fintype.card_sigma,Fintype.card_fin,mul_sum]
  calc
    _ ≤ ∑ x : V, ((incidentList h x).length+b) := by
      apply sum_le_sum
      intro x _
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le ..) _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,mul_comm (Fintype.card V)]
      exact Nat.add_le_add_right (degree_sum h nd) _

def owner (b : ℕ) (h : List (Sym2 V)) (u : BucketV b h) := u.fst

def cell (b : ℕ) (h : List (Sym2 V)) (x : V) (e : Sym2 V) : BucketV b h :=
  ⟨x,⟨bucket b h x e,Nat.lt_succ_of_le (Nat.div_le_div_right List.idxOf_le_length)⟩⟩

def cellEdge (b : ℕ) (h : List (Sym2 V)) (e : Sym2 V) :=
  s(cell b h (orientation e).1 e, cell b h (orientation e).2 e)

def partitioned (b : ℕ) (h : List (Sym2 V)) := h.toFinset.image (cellEdge b h)

omit [DecidableEq V] [Fintype V] in
theorem proj_pair {B : Type*} (π : B → V) (x y : B) :
    projectEdge π s(x,y) = s(π x,π y) := by
  unfold projectEdge leftEnd rightEnd
  rcases Sym2.eq_iff.mp (orient_eq s(x,y)) with h|h <;> rw [h.1,h.2]
  exact Sym2.eq_swap

omit [Fintype V] in
theorem proj_cell (b : ℕ) (h : List (Sym2 V)) (e : Sym2 V) :
    projectEdge (owner b h) (cellEdge b h e) = e := by
  rw [cellEdge,proj_pair]
  exact orient_eq e

omit [Fintype V] in
theorem partitioned_size (b : ℕ) (h : List (Sym2 V)) :
    (partitioned b h).card = h.toFinset.card :=
  card_image_of_injective _ (Function.LeftInverse.injective (proj_cell b h))

omit [Fintype V] in
theorem partitioned_unique (b : ℕ) (h : List (Sym2 V)) :
    Set.InjOn (projectEdge (owner b h)) ↑(partitioned b h) := by
  intro e he a ha eq
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  obtain ⟨y,_,rfl⟩ := mem_image.mp ha
  rw [proj_cell,proj_cell] at eq
  rw [eq]

omit [Fintype V] in
theorem partitioned_mem (b : ℕ) (h : List (Sym2 V)) :
    ∀ e ∈ partitioned b h, projectEdge (owner b h) e ∈ h := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  rw [proj_cell]
  exact List.mem_toFinset.mp hx

omit [Fintype V] in
theorem partitioned_rank (b : ℕ) (h : List (Sym2 V)) :
    Set.InjOn (fun e => h.idxOf (projectEdge (owner b h) e)) ↑(partitioned b h) :=
  fun _ he _ ha eq => partitioned_unique b h he ha
    ((List.idxOf_inj (partitioned_mem b h _ he)).mp eq)

end
end VFTEmulators
