import DirectedFlowCutGap.BinaryCutPriceSelection

/-! Select a stable minimum by traversing the supplied list directly. -/
namespace DirectedFlowCutGap.SequentialBinaryMinimum

open BinaryRational (Fraction)
open BinaryCutPriceSelection (Choice minimum)

def samples {A : Type} (first : A) (tail : List A) (i : Fin (tail.length + 1)) : A :=
  (first :: tail)[i.val]

private theorem samples_tail {A : Type} (first second : A) (tail : List A) :
    Fin.tail (samples first (second :: tail)) = samples second tail := by
  funext i
  rfl

def scan {A : Type} (score : A → Fraction × Nat) : A → List A → Choice A
  | first, [] =>
    let amount := score first
    ⟨first, amount.1, amount.2⟩
  | first, second :: tail =>
    let head := score first
    let rest := scan score second tail
    let compared := BinaryRational.le head.1 rest.price
    let work := head.2 + rest.charge + compared.2
    if compared.1 then ⟨first, head.1, work⟩ else ⟨rest.value, rest.price, work⟩

theorem scan_eq {A : Type} (score : A → Fraction × Nat) (first : A) (tail : List A) :
    scan score first tail = minimum score tail.length (samples first tail) := by
  induction tail generalizing first with
  | nil => rfl
  | cons second tail ih =>
    simp only [scan, ih, List.length_cons, minimum, samples_tail]
    rfl

theorem scan_map {A B : Type} (view : A → B) (left : A → Fraction × Nat) (right : B → Fraction × Nat)
    (same : ∀ a, (left a).1 = (right (view a)).1) (first : A) (tail : List A) :
    let actual := scan left first tail
    let reference := scan right (view first) (tail.map view)
    view actual.value = reference.value ∧ actual.price = reference.price := by
  induction tail generalizing first with
  | nil => exact ⟨rfl, same first⟩
  | cons second tail ih =>
    obtain ⟨value, price⟩ := ih second
    simp only [scan, List.map_cons, same first, price]
    split <;> simp only [value, and_self]

end DirectedFlowCutGap.SequentialBinaryMinimum
