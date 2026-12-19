import OnlineReachabilityPreservers.WindowStripCore
import OnlineReachabilityPreservers.SplitAudit

/-! Enumerate a supporting row in decreasing rank. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

def slot (p : Fin (2*d)) := decide (p.val < d)

def digit (p : Fin (2*d)) : Fin d :=
  ⟨if p.val < d then d-1-p.val else 2*d-1-p.val,by split <;> omega⟩

def index (b : Bool) (i : Fin d) : Fin (2*d) :=
  ⟨if b then d-1-i.val else 2*d-1-i.val,by split <;> omega⟩

omit [NeZero d] [Nontrivial (ZMod d)] in
theorem codes (b : Bool) (i : Fin d) : slot (index b i) = b ∧ digit (index b i) = i := by
  cases b <;> simp [index,slot,digit,Fin.ext_iff] <;> split <;> omega

omit [NeZero d] [Nontrivial (ZMod d)] in
theorem decreasing : StrictAnti (fun i : Fin (2*d) => rank (slot i) (digit i)) := by
  intro i j lt
  by_cases x : i.val < d
  · by_cases y : j.val < d
    · have le : (digit j).val < (digit i).val := by simp only [digit,ite_eq_left x,ite_eq_left y];omega
      have diff := mul_lt_mul_of_pos_left (show ((digit j).val:ℤ) < (digit i).val by omega)
        (show (0:ℤ) < d by omega)
      simp [rank,slot,x,y,rankRight,diff]
    simpa [gap,rank,slot,x,y,sub_pos] using gap_pos (digit j) (digit i)
  have y : ¬ j.val < d := by omega
  simp [slot,rank,x,y,rankLeft,digit]
  omega

def supportAt (e : Support N d) (i : Fin (2*d)) := endpoint e (slot i) (digit i)

theorem ranked (e : Support N d) : StrictAnti (fun i => value e.1 (supportAt e i)) := by
  simpa only [supportAt,value_endpoint] using (decreasing (d := d))

theorem support_injective (e : Support N d) : Function.Injective (supportAt e) :=
  fun _ _ eq => (ranked e).injective (congrArg (value e.1) eq)

def mainAt (g : Copy N d) (i : Fin (N+1)) := mark (spine i) g

omit [NeZero d] in
theorem main_injective (g : Copy N d) : Function.Injective (mainAt g) :=
  fun _ _ eq => spine_injective (congrArg Sigma.fst eq)

def rows : Row N d → List (Vtx N d)
  | .inl g => List.ofFn (mainAt g)
  | .inr e => List.ofFn (supportAt e)

theorem simple (i : Row N d) : (rows i).Nodup := by
  cases i with
  | inl g => exact List.nodup_ofFn.mpr (main_injective g)
  | inr e => exact List.nodup_ofFn.mpr (support_injective e)

theorem main_mem (g : Copy N d) (i : Fin (N+1)) : mainAt g i ∈ rows (.inl g) :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem end_mem (e : Support N d) (s : Bool) (u : Fin d) :
    endpoint e s u ∈ rows (.inr e) := by
  obtain ⟨l,r⟩ := codes s u
  exact List.mem_ofFn.mpr ⟨index s u,by rw [supportAt,l,r]⟩

end OnlineReachabilityPreservers.WindowStrip.Layout
