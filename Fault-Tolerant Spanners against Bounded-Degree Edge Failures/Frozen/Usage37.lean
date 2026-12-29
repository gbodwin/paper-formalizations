prelude
import Roads37
namespace Twin
open JointCover Host Fabric Flow36
variable {V E A : Type} [DecidableEq E] {g : A → V × V} {phys : E → V × V} {G : List E}
  {p : Word E} {x y : V}

def uses (e : E) (p : Word E) := mass p (fun b => hit e b.1)

theorem both (e : E) (d : Bool) (p : Word E) :
    mass p (hit (e,d)) + mass p (hit (e,!d)) = uses e p := by
  rw [← mplus,uses]
  apply list_congr
  rintro ⟨a,k⟩ _
  by_cases he : a = e
  · subst a;cases d <;> cases k <;> simp [hit]
  · simp [hit,he]

theorem reverseCost (k : Edge E) (p : Word E) :
    mass (rev p) (hit k) = mass p (hit (flip k)) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [show rev (b::p) = rev p ++ [flip b] by simp [rev],appMass,ih,mcons,mcons,mnil]
    have h : hit k (flip b) = hit (flip k) b := by
      rcases k with ⟨e,_|_⟩ <;> rcases b with ⟨f,_|_⟩ <;> simp [hit,flip]
    rw [h,Nat.add_zero,Nat.add_comm]

theorem reverseUses (e : E) (p : Word E) : uses e (rev p) = uses e p := by
  rw [← both e false,reverseCost,reverseCost,Nat.add_comm]
  exact both e false p

theorem projectCost (phys : E → V × V) (e : E) (p : Word E) :
    mass (p.map (arc phys)) (cost e) = uses e p := by
  rw [mapMass,uses]
  exact list_congr fun _ _ => by simp [arc,cost]

/-- A JointCover inventory need not record the direction or order of travel. -/
theorem orient {w : List E} (h : Trail phys x y w) (sub : w ⊆ G) :
    ∃ p, Walk phys G x y p ∧ p.length = w.length ∧ ∀ e, uses e p = mass w (hit e) := by
  induction h with
  | stay => exact ⟨[],.nil _,rfl,fun _ => rfl⟩
  | step e =>
    refine ⟨[(e,false)],.step (b := (e,false)) (sub List.mem_cons_self) (.nil _),rfl,fun _ => rfl⟩
  | flip _ ih =>
    obtain ⟨p,hp,hl,hu⟩ := ih sub
    exact ⟨rev p,reverse hp,by simp [rev,hl],fun e => (reverseUses e p).trans (hu e)⟩
  | join _ _ ih ik =>
    obtain ⟨p,hp,hl,hu⟩ := ih (fun _ hm => sub (List.mem_append_left _ hm))
    obtain ⟨r,hr,hl',hu'⟩ := ik (fun _ hm => sub (List.mem_append_right _ hm))
    refine ⟨p++r,join hp hr,by simp [hl,hl'],?_⟩
    intro e
    rw [uses,appMass,appMass,← hu,← hu']
    rfl

abbrev Bag (E : Type) := List (Nat × Word E)
abbrev Plan (A E : Type) := Key A → Bag E
def paired (xs : List A) (v : Key A → Nat) :=
  mass xs (fun a => v (a,false) + v (a,true))
def score (xs : List A) (P : Plan A E) :=
  paired xs (fun k => mass (P k) Prod.fst)
def traffic (xs : List A) (P : Plan A E) (b : Edge E) :=
  paired xs (fun k => mass (P k) (fun z => z.1 * mass z.2 (hit b)))
def weight (P : Plan A E) (a : A) :=
  mass (P (a,false)) Prod.fst + mass (P (a,true)) Prod.fst
def activity (P : Plan A E) (e : E) (a : A) :=
  mass (P (a,false)) (fun z => z.1 * uses e z.2) +
  mass (P (a,true)) (fun z => z.1 * uses e z.2)

theorem pooled (xs : List A) (P : Plan A E) (e : E) :
    mass xs (activity P e) = traffic xs P (e,false) + traffic xs P (e,true) := by
  have aux (b : Bag E) :
      mass b (fun z => z.1 * uses e z.2) =
      mass b (fun z => z.1 * mass z.2 (hit (e,false))) +
      mass b (fun z => z.1 * mass z.2 (hit (e,true))) := by
    rw [← mplus]
    exact list_congr fun _ _ => by rw [← Nat.mul_add,← both e false];rfl
  rw [traffic,traffic,paired,paired,← mplus]
  apply list_congr
  intro a _
  rw [activity,aux,aux]
  omega
end Twin
