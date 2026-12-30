import Whole36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.FullBlock
noncomputable section
namespace Uniform36
variable {V : Type} {K R M d : ℕ} {G S : SimpleGraph V}

theorem feeMono (r : R ≤ M) : fee K R d ≤ fee K M d := by
  have b := Nat.mul_le_mul r (Nat.add_le_add_right r 6)
  have h := Nat.add_le_add_right b 2
  have w : width R K ≤ width M K :=
    Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.add_le_add_right r 3) _)
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left K w) h
  have t := Nat.mul_le_mul_left (4*K) w
  unfold fee
  split_ifs <;> omega

def SharpTail (G S : SimpleGraph V) (K R : ℕ) :=
  ∀ x y, G.Reachable x y → R^K ≤ G.dist x y →
    (100000*K ≤ R ∨ K*width (100000*K) K*((100000*K)*(100000*K+6)+2) ≤ 4*G.dist x y) →
    R*(S.dist x y - G.dist x y) ≤ 4*K*G.dist x y

def common (K : ℕ) := rate K (100000*K)
def integer (K R : ℕ) := Review36.stretch K R (Peel.coefficient K) (common K)

def Uniform (G S : SimpleGraph V) (K R : ℕ) :=
  SharpTail G S K R ∧
  Review36.Covers G S K R (Peel.coefficient K) (common K) ∧
  ∀ x y, G.Reachable x y → S.Reachable x y ∧ S.dist x y ≤ integer K R (G.dist x y)

theorem bundle (hk : 2 ≤ K) (hr : 4 ≤ R) (g : LongGuarantee G S K R)
    (t : 100000*K ≤ R → ∀ x y, G.Reachable x y → R^K ≤ G.dist x y →
      R*(S.dist x y - G.dist x y) ≤ 4*K*G.dist x y) :
    Uniform G S K R := by
  have b (x y) (q : G.Reachable x y) (lo : R^K ≤ G.dist x y) :
      R*(S.dist x y-G.dist x y) ≤ 4*K*G.dist x y+fee K (100000*K) (G.dist x y) := by
    rcases le_total R (100000*K) with h|h
    · exact (g.integral x y q).trans (Nat.add_le_add_left (feeMono h) _)
    exact (t h x y q lo).trans (Nat.le_add_right _ _)
  have a := Review36.read_fixed hk g
  have c : Review36.Covers G S K R (Peel.coefficient K) (common K) := by
    refine ⟨a.1,?_⟩
    intro x y q
    obtain ⟨p,r,u,_⟩ := a.2 x y q
    refine ⟨p,r,u,?_⟩
    intro h
    have z : (S.dist x y:ℝ) ≤ G.dist x y + ((S.dist x y-G.dist x y:ℕ):ℝ) := by
      exact_mod_cast (show S.dist x y ≤ G.dist x y+(S.dist x y-G.dist x y) by omega)
    have hp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have dp : (0:ℝ) < G.dist x y := by exact_mod_cast (show 0 < G.dist x y by omega)
    apply z.trans
    apply add_le_add_right
    rw [← mul_div_assoc,le_div_iff₀' hp,common,rate,add_mul,div_mul_cancel₀ _ dp.ne']
    exact_mod_cast b x y q h.le
  refine ⟨?_,c,(Review36.integer_cover c).2⟩
  intro x y q lo h
  rcases h with h|h
  · exact t h x y q lo
  simpa [fee,h] using b x y q lo

theorem ordered (hk : 2 ≤ K) :
    (∀ R, Monotone (integer K R)) ∧
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ R ≥ 4, ∀ d ≥ N,
      (integer K R d:ℝ) ≤ d + (4*(K:ℝ)+η)*Review36.scale K R d :=
  ⟨fun _ => Review36.monotone_stretch ..,
    Review36.eventual_envelope hk (Peel.limit hk) (fixed_limit K (100000*K))⟩
end Uniform36
end
