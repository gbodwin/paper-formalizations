import WSCuts
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Machine GraphRegularity.Cost
open NotesBridge
namespace SelectorRun.WS
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
open LP

/-- Direct sign/indicator table. No denominator arithmetic to form the
difference of two basis entries, since their tags are disjoint. -/
def cell (d : Fin n → ℕ) (g : Guess n) : Row n → Var n → ℚ
  | .inl (a,u,i),k => if k = .inl (a,i) then (if u then 1 else -1) else 0
  | .inr (.inl (none,p)),k => if k = .inr p then -1 else 0
  | .inr (.inl (some a,p)),k =>
      if k = .inr p then 1 else if k = .inl (a,if a then p.1 else p.2) then -1 else 0
  | .inr (.inr (a,true)),k => basis (.inl (a,if a then g.i else g.j)) k
  | .inr (.inr (a,false)),k => Sum.elim (fun p => if p.1 = a then (d p.2 : ℚ) else 0) (fun _ => 0) k

theorem cell_eq (d : Fin n → ℕ) (g : Guess n) : cell d g = coeff d g := by
  funext r k
  rcases r with ⟨a,u,i⟩|(⟨o,p⟩|⟨a,u⟩)
  · cases u <;> simp [cell,coeff,basis]; split <;> simp
  · rcases o with _|a
    · simp [cell,coeff,basis]; split <;> simp
    · cases a <;> cases k <;> simp [cell,coeff,basis] <;> split <;> simp
  · cases u <;> rfl

def send (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :=
  let t := tags n
  let p := encode ⟨cell d g,rhs g,obj A⟩ t.1.1 t.1.2
  ((L p.1).map unpack,t.2+p.2)

def sendTime (n : ℕ) := 500*(n+1)^2+marshal n

theorem send_spec (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :
    (send L A d g).1 = adapter (asLP L) A d g ∧ (send L A d g).2 ≤ sendTime n := by
  have h := (Nat.le_add_right _ _).trans (buffer_cost (program A d g))
  unfold send
  simp only [tags_eq,cell_eq]
  exact ⟨rfl,Nat.add_le_add (tags_work _) h⟩

def request (s : ℕ) (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :
    Run (List (Pair n)) :=
  let x := send L A d g
  match x.1 with
  | none => ([],x.2)
  | some P =>
    let m := masks s P
    (m.1,x.2+m.2)

theorem request_spec (ha : Input A b) (hs : OutputBound (asLP L) (b+2*W d+1) s)
    {g : Guess n} (hg : g ∈ requests d) :
    (request s L A d g).1 = branch (adapter (asLP L)) A d g ∧
    (request s L A d g).2 ≤ sendTime n+maskTime n s := by
  obtain ⟨e,t⟩ := send_spec L A d g
  simp only [request,branch,e]
  cases he : adapter (asLP L) A d g with
  | none => exact ⟨rfl,t.trans (Nat.le_add_right _ _)⟩
  | some P =>
    obtain ⟨u,v⟩ := masks_spec (P := P) (output_size ha hs g hg P he)
    exact ⟨u,Nat.add_le_add t v⟩

def batchW (s : ℕ) (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) :
    List (Guess n) → Batch n
  | [] => ⟨[],1,0⟩
  | g::gs =>
    let x := request s L A d g
    let y := batchW s L A d gs
    let z := cat y.masks x.1
    ⟨z.1,x.2+y.work+z.2+8,y.queries+1⟩

def singleTime (n s : ℕ) := sendTime n + maskTime n s + (4*(2*n)+1) + 8

theorem batch_spec (ha : Input A b) (hs : OutputBound (asLP L) (b+2*W d+1) s)
    (gs : List (Guess n)) (hg : ∀ g ∈ gs, g ∈ requests d) :
    let t := batchW s L A d gs
    t.masks = gs.flatMap (branch (adapter (asLP L)) A d) ∧
    t.work ≤ gs.length*singleTime n s+1 ∧ t.queries = gs.length := by
  induction gs with
  | nil => simp [batchW]
  | cons g gs ih =>
    obtain ⟨e,h⟩ := request_spec ha hs (hg g (by simp))
    obtain ⟨u,v,q⟩ := ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
    obtain ⟨x,_,len⟩ := one_ok (adapter (asLP L)) A d g
    rw [x,← e] at len
    simp only [batchW,cat_eq,List.flatMap_cons,List.length_cons,Nat.succ_mul]
    refine ⟨by rw [e,u],?_,by rw [q]⟩
    unfold singleTime at v ⊢
    omega

end SelectorRun.WS
