import LocalError.Draws

namespace LocalError.Bernoulli
open Finset
variable {V : Type} {t : ℕ}

/-- The mathematical label set. The actual algorithm below only compares
a label with the clipped numerator and never constructs this set. -/
def cut (t k : ℕ) := (univ : Finset (Fin t)).filter fun x => x.val < min k t

theorem cut_card (t k : ℕ) : (cut t k).card = min k t := by
  let g := fun x : Fin (min k t) => (⟨x.val,x.isLt.trans_le (min_le_right _ _)⟩ : Fin t)
  have h : (cut t k) = univ.image g := by
    ext x
    constructor
    · intro hx
      exact mem_image.mpr ⟨⟨x.val,(mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
    · intro hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,a.isLt⟩
  have hg : Function.Injective g := fun _ _ e => Fin.ext (congrArg (Fin.val (n := t)) e)
  rw [h,card_image_of_injective _ hg,
    card_univ,Fintype.card_fin]

structure Batch (V : Type) where
  chosen : List V
  count : ℕ
  tests : ℕ
deriving Repr

def collect (k : ℕ) (f : V → Fin t) : List V → Batch V
  | [] => ⟨[],0,0⟩
  | v::vs =>
    let b := collect k f vs
    if (f v).val < k then ⟨v::b.chosen,b.count+1,b.tests+1⟩
    else ⟨b.chosen,b.count,b.tests+1⟩

theorem collect_spec (k : ℕ) (f : V → Fin t) (vs : List V) :
    let b := collect k f vs
    b.chosen = vs.filter (fun v => decide ((f v).val < k)) ∧
      b.count = b.chosen.length ∧ b.tests = vs.length := by
  induction vs with
  | nil => simp [collect]
  | cons v vs ih =>
    obtain ⟨he,hc,ht⟩ := ih
    by_cases h : (f v).val < k <;> simp [collect,h,hc,ht,he]

structure Result (V : Type) (t : ℕ) where
  label : Option (V → Fin t)
  chosen : List V
  attempts : ℕ
  tests : ℕ
  insertions : ℕ

/-- Consume complete labelings up to the first acceptable one or exhaustion.
No list of accepted outcomes is enumerated. -/
def consume (vs : List V) (k cap : ℕ) :
    (j : ℕ) → (Fin j → V → Fin t) → Result V t
  | 0,_ => ⟨none,[],0,0,0⟩
  | j+1,tape =>
    let b := collect k (tape 0) vs
    if b.count ≤ cap then ⟨some (tape 0),b.chosen,1,b.tests,b.count⟩
    else
      let tail := consume vs k cap j (Fin.tail tape)
      ⟨tail.label,tail.chosen,tail.attempts+1,tail.tests+b.tests,tail.insertions+b.count⟩

def sampleTape (vs : List V) (k : ℕ) {j : ℕ} (tape : Fin j → V → Fin t) : Result V t :=
  let b := min k t
  consume vs b (vs.length*b/t) j tape

/-- Three scalar setup operations (minimum, multiplication, division),
two operations per label (read and test), one count increment per hit,
one capacity comparison per attempted labeling. -/
def operations (o : Result V t) : ℕ := 3 + 2*o.tests + o.insertions + o.attempts

theorem consume_work (vs : List V) (k cap j : ℕ) (tape : Fin j → V → Fin t) :
    let o := consume vs k cap j tape
    o.attempts ≤ j ∧ o.tests = vs.length*o.attempts ∧ o.insertions ≤ o.tests := by
  induction j with
  | zero => simp [consume]
  | succ j ih =>
    obtain ⟨he,hc,ht⟩ := collect_spec k (tape 0) vs
    have hle : (collect k (tape 0) vs).count ≤ vs.length := by
      rw [hc,he]
      exact List.length_filter_le _ _
    obtain ⟨ha,hb,hi⟩ := ih (Fin.tail tape)
    rw [consume]
    dsimp only
    split
    · simp [ht,hle]
    · exact ⟨Nat.succ_le_succ ha,by rw [hb,ht,Nat.mul_succ],Nat.add_le_add hi (hle.trans ht.ge)⟩

theorem work (vs : List V) (k : ℕ) {j : ℕ} (tape : Fin j → V → Fin t) :
    let o := sampleTape vs k tape
    o.attempts ≤ j ∧ o.tests = vs.length*o.attempts ∧ o.insertions ≤ o.tests ∧
    operations o ≤ 3 + (3*vs.length+1)*o.attempts ∧
    operations o ≤ 3 + (3*vs.length+1)*j := by
  intro o
  obtain ⟨ha,hb,hi⟩ := consume_work vs (min k t) (vs.length*min k t/t) j tape
  have h : operations o ≤ 3 + (3*vs.length+1)*o.attempts := by
    change o.tests = vs.length*o.attempts at hb
    change o.insertions ≤ o.tests at hi
    rw [operations,add_mul,one_mul,mul_assoc,← hb]
    omega
  exact ⟨ha,hb,hi,h,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _)⟩

end LocalError.Bernoulli
