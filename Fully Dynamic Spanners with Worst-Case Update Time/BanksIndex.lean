import BanksRows
namespace DynamicSpanners.Regroup.Link.Cycle
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Inverse bucket list, retained even while a scan is paused. -/
def inv (t : Table V) (e : Edge V) := univ.filter fun p => e ∈ t p

theorem rekey (S : Finset V) (g : Scene V) (t : Table V) (e a : Edge V) :
    inv (setArc S g t e) a = if a=e then keys S g e else inv t a := by
  ext p
  by_cases h : a=e
  · subst a;simp [inv,set_mem]
  · simp [inv,set_mem,h]

theorem index_inv (S : Finset V) (g : Scene V) (e : Edge V) :
    inv (index S g) e = keys S g e := by
  ext p
  simp only [inv,mem_filter,mem_univ,true_and,index]
  by_cases h : e ∈ g.graph <;> simp [keys,h]

/-- Rewrite only the old and new posting lists. -/
def sparse (S : Finset V) (g : Scene V) (t : Table V) (e : Edge V) : Table V :=
  let put := fun p => insert e (t p)
  let del := fun p => (t p).erase e
  let old := inv t e
  let fresh := keys S g e
  fun p => if p ∈ fresh then put p else if p ∈ old then del p else t p

theorem sparse_eq (S : Finset V) (g : Scene V) (t : Table V) (e : Edge V) :
    sparse S g t e = setArc S g t e := by
  funext p
  by_cases h : e ∈ t p
  · simp [sparse,setArc,inv,h]
  · simp [sparse,setArc,inv,h]

def Light (t : Table V) := ∀ e, (inv t e).card ≤ 92*92

def volume (g : Scene V) (S : Finset V) (t : Table V) (e : Edge V) :=
  (ports g e).card + (ports g e.swap).card + (inv t e).card + (keys S g e).card

theorem rewrite_bound {g : Scene V} (ng : Narrow 92 g) (S : Finset V) {t : Table V}
    (ht : Light t) (e : Edge V) :
    Light (setArc S g t e) ∧ volume g S t e ≤ 2*92 + 2*(92*92) := by
  constructor
  · intro a
    rw [rekey]
    split
    · exact keys_bound ng ..
    · exact ht _
  · have a := ng e
    have b := ng e.swap
    have c := ht e
    have d := keys_bound ng S e
    unfold volume;omega

def Sound (w : Server V) := Light w.1.table ∧ Light w.2.table

def touches (S : Finset V) (w : Worker V) (j : Job V) :=
  let p := match j with
    | .beginOp z => (act w.state z,z.tag)
    | .visit e => (w.state,e)
  volume p.1 S w.table p.2 + volume p.1 S (setArc S p.1 w.table p.2) p.2.swap

def loadOf (S : Finset V) (w : Server V) : Task V → ℕ
  | .inl j => touches S w.1 j
  | .inr j => touches S w.2 j

def cap := 2*(2*92+2*(92*92))

theorem performed (S : Finset V) (w : Worker V) (j : Job V) (h : Light w.table)
    (ng : Narrow 92 (perform S w j).state) :
    Light (perform S w j).table ∧ touches S w j ≤ cap := by
  have both (g : Scene V) (n : Narrow 92 g) (e : Edge V) :
      Light (refreshBoth S g w.table e) ∧
        volume g S w.table e + volume g S (setArc S g w.table e) e.swap ≤ cap := by
    obtain ⟨p,b⟩ := rewrite_bound n S h e
    obtain ⟨q,c⟩ := rewrite_bound n S p e.swap
    exact ⟨q,by rw [cap,Nat.two_mul];exact Nat.add_le_add b c⟩
  cases j with
  | beginOp z => exact both _ ng z.tag
  | visit e => exact both _ ng e

theorem executed (S : Finset V) (w : Server V) (j : Task V) (h : Sound w)
    (ng : Thin 92 (raw (execute S w j))) :
    Sound (execute S w j) ∧ loadOf S w j ≤ cap := by
  cases j with
  | inl i =>
    obtain ⟨a,b⟩ := performed S w.1 i h.1 ng.1
    exact ⟨⟨a,h.2⟩,b⟩
  | inr i =>
    obtain ⟨a,b⟩ := performed S w.2 i h.2 ng.2
    exact ⟨⟨h.1,a⟩,b⟩
end DynamicSpanners.Regroup.Link.Cycle
