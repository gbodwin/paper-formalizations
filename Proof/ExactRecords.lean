import ExactWidth
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open Tariff
def emitRow (p : Ports n m N) (d : Rows n m) (A : Ids m) (b : ℕ) (v : Key N × ℕ)
    (acc : List (Row N)) :=
  let y := Tariff.lookup d (A.filter (fun e => p.key e = v.1))
  ((⟨v.2,(ends v.1).1,(ends v.1).2,y.1.getD (tiny N b m)⟩ : Row N)::acc,y.2+16)

def makeRows (p : Ports n m N) (d : Rows n m) (A : Ids m) (b : ℕ) :=
  let c := allKeys N
  let entries := c.1.filter (fun k => decide ((p.up A).Adj (ends k).1 (ends k).2))
  let out := sweep (emitRow p d A b) [] entries.zipIdx
  (out.1,8*(N*N+1)+c.2+c.1.length*(12*m+8)+out.2)

theorem makeRows_spec (p : Ports n m N) (d : Rows n m) (A : Ids m) {z : ℕ}
    (hm : m+1 ≤ z) (hN : N*N+1 ≤ z) :
    (makeRows p d A b).1 = records p d A b ∧ (makeRows p d A b).2 ≤ 64*z^3 := by
  obtain ⟨he,hc,hl⟩ := all_spec N
  unfold makeRows
  dsimp only
  rw [he]
  let xs := (keysOf (p.up A)).zipIdx
  have hx : xs.length ≤ N*N := by
    unfold xs keysOf
    rw [List.length_zipIdx]
    exact (List.length_filter_le _ _).trans hl
  have ho := sweep_spec (emitRow p d A b) [] (24*m+16)
    (by
      intro v acc
      apply Nat.add_le_add_right
      exact (lookup_spec _ _).2.trans (by omega)) xs
  constructor
  · change (sweep (emitRow p d A b) [] xs).1 = xs.map (row (price p d A b))
    rw [ho.1]
    suffices ∀ l : List (Key N × ℕ),
        l.foldr (fun v acc => (emitRow p d A b v acc).1) [] = l.map (row (price p d A b)) from this xs
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.foldr_cons,ih,List.map_cons]
      rfl
  · have hz : 1 ≤ z := by omega
    have h₀ := power hN hz 2 (by decide)
    have h₁ : (catalog N).length*(12*m+8) ≤ z*(12*z) := by gcongr <;> omega
    have h₂ : xs.length*(24*m+16) ≤ z*(24*z) := by gcongr <;> omega
    have h₃ : (N*N)^2 ≤ z^2 := by gcongr;omega
    rw [show z*(12*z) = 12*z^2 by ring] at h₁
    rw [show z*(24*z) = 24*z^2 by ring] at h₂
    have h₄ : z^2 ≤ z^3 := Nat.pow_le_pow_right hz (by decide)
    apply le_trans (Nat.add_le_add_left ho.2 _)
    omega

end LightEFTSpanners.NativeWeighted.Layers.Exact
