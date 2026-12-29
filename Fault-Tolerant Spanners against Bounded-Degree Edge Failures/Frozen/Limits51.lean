prelude
import Window51
namespace Prose51
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38
variable {u x N t D B W f q A P ρ : Nat}
  {input K G : List (LocalGraph.E N)}

theorem chooseW (z : Scale N t P u x) (pf : 1≤f) :
    ∃ W, W^(2*u) ≤ f^(2*u)*N ∧ f^(2*u)*N < (W+1)^(2*u) ∧
      f*x^10≤W ∧ W≤f*(x+1)^10 := by
  have pu := z.two
  have a : 0<2*u := by omega
  obtain ⟨w,low,up⟩ := root (f^(2*u)*N) _ a
  refine ⟨w,low,up,?_,?_⟩
  · have e : (f*x^10)^(2*u) ≤ f^(2*u)*N := by
      rw [Nat.mul_pow,← Nat.pow_mul,show 10*(2*u)=20*u by omega]
      exact Nat.mul_le_mul_left _ z.low
    have := (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt a)).mp (Nat.lt_of_le_of_lt e up)
    omega
  · have e : f^(2*u)*N < (f*(x+1)^10)^(2*u) := by
      rw [Nat.mul_pow,← Nat.pow_mul,show 10*(2*u)=20*u by omega]
      exact Nat.mul_lt_mul_of_pos_left z.high (Nat.pow_pos pf)
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_left (Nat.ne_of_gt a)).mp (Nat.lt_of_le_of_lt low e))

def factor (N B D ρ : Nat) :=
  (2^20*threshold N B D^40)*(ρ+3*L N*span D (L N)+1)

theorem total (z : Scale N t (threshold N B D) u x) (hn : 0<N) (pb : 0<B)
    (pw : 0<W) (up : W≤f*(x+1)^10) (hq : q≤3*u*(x+1)^7)
    (priceK : K.length≤N*f*(x+1)^20*ρ) :
    ∃ b, b^t ≤ N ∧
      K.length + allowance q N W B u D ≤ N*f*b*factor N B D ρ := by
  obtain ⟨b,ok,a⟩ := z.budget hn
  refine ⟨b,ok,?_⟩
  have g : (x+1)^20 ≤ b*(2^20*threshold N B D^40) := by
    apply Nat.le_trans (Nat.pow_le_pow_left (show x+1≤2*x by have := z.large;omega) _)
    rw [Nat.mul_pow,Nat.mul_left_comm b]
    exact Nat.mul_le_mul_left _ a
  apply Nat.le_trans (Nat.add_le_add priceK (coverPrice z hn pb pw up hq))
  unfold factor
  rw [←Nat.mul_add,← Nat.mul_assoc (N*f*b),Nat.mul_assoc (N*f) b]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ g) (Nat.le_succ _)

theorem stretch (pu : 2≤u) (ut : u≤t) (pd : 0<D) :
    reach u D ≤ (480*D*t^22)^(42*t) := by
  have pos : 0<480*D*t^22 :=
    Nat.mul_pos (Nat.mul_pos (by decide) pd) (Nat.pow_pos (by omega))
  apply Nat.le_trans _ (Nat.pow_le_pow_right pos (show 40*u+2≤42*t by omega))
  apply Nat.pow_le_pow_left
  unfold span
  rw [show 480=80*2*3 by decide,Nat.pow_succ t 21,Nat.pow_succ t 20]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ ut))) (Nat.mul_le_mul (Nat.pow_le_pow_left ut _) (Nat.mul_le_mul_left _ ut)))
  apply Nat.le_of_eq;ac_rfl

theorem keep (nd : input.Nodup) (hn : 0<N) (hf : 1≤f)
    (e : t=1 ∨ N≤f ∨ N<threshold N B D^40) (ρ : Nat) :
    ∃ b, b^t≤N ∧ Rounding.result id input input f 1 (N*f*b*factor N B D ρ) := by
  have sz := simple_size (phys:=id) LocalGraph.mem (fun _ _ m => m) input nd
  rw [LocalGraph.size] at sz
  have g : threshold N B D^40 ≤ factor N B D ρ :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have p := Nat.lt_of_lt_of_le (Nat.pow_pos (by have := (terms N B D).1;omega)) g
  have sp : FaultSpanner id input input f 1 := ⟨fun _ h => h,
    fun _ _ _ _ _ _ k => by rwa [Nat.mul_one]⟩
  have m : ∃ b, b^t≤N ∧ N≤f*b*factor N B D ρ := by
    rcases e with a|a|a
    · exact ⟨N,by simp [a],Nat.le_trans (Nat.le_mul_of_pos_left _ hf)
        (Nat.le_mul_of_pos_right _ p)⟩
    · exact ⟨1,by rw [Nat.one_pow];exact hn,by rw [Nat.mul_one];exact Nat.le_trans a (Nat.le_mul_of_pos_right _ p)⟩
    · exact ⟨1,by rw [Nat.one_pow];exact hn,Nat.le_trans (Nat.le_of_lt a)
        (Nat.le_trans g (Nat.le_mul_of_pos_left _ (Nat.mul_pos hf (by decide))))⟩
  obtain ⟨b,c,k⟩ := m
  exact ⟨b,c,nd,sp,by rw [Nat.mul_assoc N f,Nat.mul_assoc N];exact Nat.le_trans sz (Nat.mul_le_mul_left _ k)⟩
end Prose51
