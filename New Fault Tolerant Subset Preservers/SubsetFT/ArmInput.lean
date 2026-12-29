import SubsetFT.Asymptotic
import SubsetFT.DistanceReview
namespace SubsetFT.ArmTie
open Scale Rect Review Attach
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {n : Nat}

abbrev link (L : Edges n) : Rel n := fun u v => (u,v) ∈ L ∨ (v,u) ∈ L

theorem symmetric (L : Edges n) : Symm (link L) := fun _ _ e => Or.symm e

theorem lower {G : Rel n} (D : Fin n → Nat)
    (h : ∀ u v, G u v → D v ≤ D u + 1) {s t d}
    (q : Walk G (unit n) s t d) : D t ≤ D s + d := by
  induction q with
  | nil => exact Nat.le_refl _
  | @step u v a _ e ih =>
    exact Nat.le_trans (h u v e) (Nat.succ_le_succ ih)

def chain (G : Rel n) (t : Fin n) : Fin n → List (Fin n) → Prop
  | s, [] => s = t
  | s, y::ys => G s y ∧ chain G t y ys

theorem path {G : Rel n} {s t : Fin n} {l : List (Fin n)} (h : chain G t s l) :
    route G (unit n) t s l l.length := by
  induction l generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons y ys ih => exact ⟨h.1,_,ih h.2,Nat.add_comm _ _⟩

abbrev base : Rel 9 := link [(0,1),(1,2),(2,3),(3,4),(4,5),(4,8),(8,6),(4,7)]
def label (D : List Nat) (v : Fin n) : Nat := D[v.val]?.getD 0
def dist : Fin 9 → Nat := label [0,1,2,3,4,5,6,5,5]
abbrev targets : List (Fin 9) := [5,6,7]

theorem baseOpt (t : Fin 9) (h : t ∈ targets) : Best base (unit 9) 0 t (dist t) := by
  constructor
  · simp [targets] at h
    rcases h with rfl | rfl | rfl
    · exact list_to_walk (path (l := [1,2,3,4,5]) (by simp only [chain]; decide))
    · exact list_to_walk (path (l := [1,2,3,4,8,6]) (by simp only [chain]; decide))
    · exact list_to_walk (path (l := [1,2,3,4,7]) (by simp only [chain]; decide))
  · intro c q
    have k := lower dist (G := base) (by decide +kernel) q
    exact Nat.zero_add c ▸ (show dist t ≤ 0 + c from k)

def box : Box 9 1 where
  G := base
  S := [0]
  T := targets
  d := fun _ => dist
  ns := by decide
  nt := by decide
  opt := by simp only [List.mem_singleton]; rintro u rfl; exact baseOpt
  gap := by decide +kernel

abbrev below (i v : Fin 9) := (i.val ≤ 4 ∧ i.val ≤ v.val) ∨ i = v ∨ i = 8 ∧ v = 6
def par (i : Fin 9) : Fin 9 :=
  if i.val ≤ 4 then i - 1 else if i = 6 then 8 else 4
def leaf (i : Fin 9) : Fin 9 := if i.val ≤ 5 then 5 else if i = 7 then 7 else 6

theorem forced {H : Rel 9} (sub : Sub H base) (i : Fin 9) (hi : i ≠ 0)
    {v d} (q : Walk H (unit 9) 0 v d) (hv : below i v) : H (par i) i := by
  induction q with
  | nil => exact False.elim ((show ∀ x : Fin 9, x ≠ 0 → ¬below x 0 by decide) i hi hv)
  | @step u v _ _ e ih =>
    by_cases mem : below i u
    · exact ih mem
    have cutEdge : ∀ x u v : Fin 9, x ≠ 0 → base u v → ¬below x u → below x v →
        (u,v) = (par x,x) := by decide +kernel
    have eq := cutEdge i u v hi (sub e) mem hv
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    exact (show u = par i from a) ▸ (show v = i from b) ▸ e

def code (e : Fin 9 × Fin 9) :=
  if par e.2 = e.1 then e.2.val - 1 else e.1.val - 1

/-- Every base tree edge occurs even if we require only the three reachabilities. -/
theorem hard : box.forces false 8 := by
  intro H sub reach L cover
  have all : List.range 8 ⊆ L.map code := by
    intro k hk
    have lt := List.mem_range.mp hk
    let i : Fin 9 := ⟨k+1,by omega⟩
    have pos : i ≠ 0 := by simp [i,Fin.ext_iff]
    have need : ∀ x : Fin 9, x ≠ 0 → leaf x ∈ targets ∧ below x (leaf x) ∧
        code (par x,x) = x.val - 1 ∧ code (x,par x) = x.val - 1 := by decide +kernel
    obtain ⟨ht,hb,c,d⟩ := need i pos
    obtain ⟨_,q,_⟩ := reach 0 (by decide) (leaf i) ht
    rcases cover (forced sub i pos q hb) with e|⟨_,e⟩
    · exact List.mem_map.mpr ⟨_,e,c⟩
    · exact List.mem_map.mpr ⟨_,e,d⟩
  simpa using List.nodup_range.length_le_of_subset all

/-- Exact gap, tight target capacity and a finite constant-2 input of the
form in Hypothesis 36. This makes no assumption about an infinite family. -/
theorem finiteInput : Instance36 9 1 2 ∧ box.d 0 6 = box.d 0 5 + 1 ∧
    box.T.length ^ 2 * 1 = 9 * 1 ∧ box.forces false 8 := by
  refine ⟨⟨1,8,box,⟨by simp,fun _ => ⟨symmetric _,?_⟩⟩,by decide,by decide,
    by decide,by decide,hard⟩,rfl,rfl,hard⟩
  change ∀ i, ¬base i i
  decide

end SubsetFT.ArmTie
