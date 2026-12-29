import VFTEmulators.Stable
import VFTEmulators.Pieces

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {b k : ℕ} {h g : List (Sym2 V)}

theorem next_pair (x y : V) : nextVertex x s(x,y) = y := by
  unfold nextVertex
  rcases Sym2.eq_iff.mp (orient_eq s(x,y)) with eq|eq <;> rw [eq.1,eq.2] <;> split <;> simp_all

inductive Spells (g : List (Sym2 V)) (b : ℕ) :
    V → Sym2 V → List (Fin b) → List (Sym2 V) → Prop
  | nil {x : V} {e : Sym2 V} : Spells g b x e [] []
  | cons {x : V} {e a : Sym2 V} {i : Fin b} {is : List (Fin b)} {p : List (Sym2 V)} :
    (incidentList g x)[bucket b g x e*b+i.val]? = some a →
    Spells g b (nextVertex x a) a is p → Spells g b x e (i::is) (a::p)

theorem Spells.det {x : V} {e : Sym2 V} {is : List (Fin b)} {p q : List (Sym2 V)}
    (hp : Spells g b x e is p) (hq : Spells g b x e is q) : p = q := by
  induction hp generalizing q with
  | nil => cases hq; rfl
  | cons h _ ih =>
    cases hq with
    | cons h' t =>
      cases Option.some.inj (h.symm.trans h')
      exact congrArg (List.cons _) (ih t)

local notation "B" => BucketV b h
local notation "J" => partitioned b h
local notation "π" => owner b h
local notation "proj" => projectEdge (owner b h)

theorem cell_bucket {x : B} {e : Sym2 B} (m : e ∈ J) (v : x ∈ e) :
    bucket b h (π x) (proj e) = x.2.val := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp m
  rw [proj_cell]
  rcases Sym2.mem_iff.mp v with rfl|rfl <;> rfl

theorem incident_proj {x : B} {e : Sym2 B} (v : x ∈ e) : π x ∈ proj e := by
  induction e using Sym2.ind with
  | _ a c =>
    rw [proj_pair]
    rcases Sym2.mem_iff.mp v with rfl|rfl <;> simp

theorem make_word (hb : 0 < b) (pre : g <+: h) {x y : B} {p : List (Sym2 B)}
    (t : Travel J x p y) (old : ∀ a ∈ p, proj a ∈ g)
    {e : Sym2 B} (me : e ∈ J) (ve : x ∈ e) (em : proj e ∈ g) :
    ∃ is : List (Fin b), is.length = p.length ∧
      visit g b (π x) (proj e) is = some (π y) ∧
      Spells g b (π x) (proj e) is (p.map proj) := by
  induction t generalizing e with
  | nil => exact ⟨[],rfl,rfl,.nil⟩
  | @cons x z y p edge _ ih =>
    have a := old s(x,z) (by simp)
    obtain ⟨is,len,ok,sp⟩ := ih (fun u hu => old _ (List.mem_cons_of_mem _ hu))
      edge.2 (by simp) a
    have v : x ∈ s(x,z) := by simp
    have eq : bucket b g (π x) (proj e) = bucket b g (π x) (proj s(x,z)) := by
      rw [← bucket_stable pre em (incident_proj ve),← bucket_stable pre a (incident_proj v),
        cell_bucket me ve,cell_bucket edge.2 v]
    let A := incidentList g (π x)
    let m := A.idxOf (proj s(x,z))
    let i : Fin b := ⟨m%b,Nat.mod_lt _ hb⟩
    have get : A[bucket b g (π x) (proj e)*b+i.val]? = some (proj s(x,z)) := by
      rw [eq]
      change A[m/b*b + m%b]? = _
      rw [mul_comm,add_comm,Nat.mod_add_div]
      exact List.getElem?_idxOf (incident_mem a (incident_proj v))
    have step : nextVertex (π x) (proj s(x,z)) = π z := by rw [proj_pair,next_pair]
    refine ⟨i::is,by simp [len],?_,.cons get ?_⟩
    · unfold A at get
      rw [visit_step,get]
      simpa [step] using ok
    · rw [step]
      exact sp

omit [DecidableEq V] in
theorem dir_pair (x y : V) : ∃ dir : Bool, directed s(x,y) dir = (x,y) := by
  rcases Sym2.eq_iff.mp (orient_eq s(x,y)) with eq|eq
  · exact ⟨true,Prod.ext eq.1 eq.2⟩
  exact ⟨false,Prod.ext eq.2 eq.1⟩

def spellSlot (g : List (Sym2 V)) (q : Slot V b k) (p : List (Sym2 V)) :=
  ∃ t, p = q.1 :: t ∧ Spells g b (directed q.1 q.2.1).2 q.1
    ((List.ofFn q.2.2.2).take q.2.2.1.val) t

theorem spell_unique {q : Slot V b k} {p r : List (Sym2 V)}
    (a : spellSlot g q p) (c : spellSlot g q r) : p = r := by
  obtain ⟨_,rfl,t⟩ := a
  obtain ⟨_,rfl,u⟩ := c
  rw [t.det u]

theorem word_exists {α : Type*} {n : ℕ} (u : List α) (h : u.length = n) :
    ∃ f : Fin n → α, List.ofFn f = u := by
  subst n
  exact ⟨u.get,List.ofFn_get _⟩

end
end VFTEmulators
