import MLWAS.Probe
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}

abbrev Move (V : Type) := OptionId V × Finset V
variable {p : Move V}

def moves (G : Graph V) := options G.E G ×ˢ (univ : Finset (Finset V))
def add (G : Graph V) (H : Edges V) (p : Move V) :=
  attachAll G H p.2 (Cube.ends p.1.1) (scale p.1.2)
def servesPair (H : Edges V) (o : OptionId V) (D : Trip G) :=
  Within G (H ∪ add G H (o,{D.x,D.y})) D.x D.y (limit D)
def wins (H : Edges V) (p : Move V) (D : Trip G) :=
  D.x ∈ p.2 ∧ D.y ∈ p.2 ∧ servesPair H p.1 D

def value (H : Edges V) (p : Move V) (D : Trip G) : ℝ :=
  if wins H p D then 1/(scale p.1.2:ℝ) else 0
def gain (H : Edges V) (T : Finset (Trip G)) (p : Move V) := ∑ D ∈ T, value H p D
def merit (H : Edges V) (T : Finset (Trip G)) (p : Move V) := gain H T p / p.2.card
def Top (H : Edges V) (T : Finset (Trip G)) (p : Move V) :=
  p ∈ moves G ∧ ∀ q ∈ moves G, merit H T q ≤ merit H T p

theorem value_pos (H : Edges V) (p : Move V) (D : Trip G) : 0 ≤ value H p D := by
  unfold value; split <;> positivity

theorem merit_pos (H : Edges V) (T : Finset (Trip G)) (p : Move V) : 0 ≤ merit H T p :=
  div_nonneg (sum_nonneg fun D _ => value_pos H p D) (Nat.cast_nonneg _)

theorem gain_eq (H : Edges V) (T : Finset (Trip G)) (p : Move V) :
    gain H T p = ((T.filter (wins H p)).card:ℝ) / scale p.1.2 := by
  unfold gain value
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

theorem credit (h : Top H T p) (q : Move V) (m : q ∈ moves G) :
    gain H T q ≤ merit H T p * q.2.card := by
  by_cases z : q.2.card = 0
  · have : gain H T q = 0 := by
      apply sum_eq_zero
      intro D _
      unfold value
      exact ite_eq_right (fun w => (card_pos.mpr ⟨_,w.1⟩).ne' z)
    simp [this,z]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))).mp (h.2 q m)

theorem cost_bound (G : Graph V) (H : Edges V) (p : Move V) :
    add G H p ⊆ G.E ∧ (add G H p).card ≤ 4*p.2.card*scale p.1.2 := by
  refine ⟨attach_sub,attach_card.trans ?_⟩
  convert Nat.mul_le_mul_right (p.2.card*(2*scale p.1.2)) (Cube.two p.1.1) using 1 <;> ring

theorem included (w : wins H p D) : Within G (H ∪ add G H p) D.x D.y (limit D) := by
  obtain ⟨hx,hy,t,b,r⟩ := w
  refine ⟨_,b,r.mono (union_subset_union_right ?_)⟩
  have sub : ({D.x,D.y} : Finset V) ⊆ p.2 := by
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  intro e he
  obtain ⟨⟨z,x⟩,m,g⟩ := mem_biUnion.mp he
  obtain ⟨a,b⟩ := mem_product.mp m
  exact mem_biUnion.mpr ⟨(z,x),mem_product.mpr ⟨a,sub b⟩,g⟩

def owed (G : Graph V) (S : Finset V) (H : Edges V) :=
  (demand G S).filter (Miss H)

abbrev Groups (V : Type) := Sym2 V → Finset V

def allowed (K H : Edges V) (J : Groups V) (D : Trip G) :=
  (K \ H).filter fun e => D.x ∈ J e ∧ D.y ∈ J e

def Routes (G : Graph V) (S : Finset V) (K H : Edges V) (J : Groups V) :=
  ∀ D ∈ owed G S H, Within G (H ∪ allowed K H J D) D.x D.y (limit D)

def load (K H : Edges V) (J : Groups V) := ∑ e ∈ K \ H, (J e).card

theorem all_routes (ok : Spans G K (2*G.W) S) (H : Edges V) :
    Routes G S K H (fun _ => S) := by
  intro D h
  obtain ⟨_,hx,hy,_⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨_,w,b⟩ := ok.2 _ hx _ hy _ D.path
  refine ⟨_,b,w.mono ?_⟩
  intro e he
  by_cases m : e ∈ H
  · exact mem_union_left _ m
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,m⟩,hx,hy⟩)

end
end MLWAS.Continuous.Probe

