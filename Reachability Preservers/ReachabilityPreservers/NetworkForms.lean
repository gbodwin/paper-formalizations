import ReachabilityPreservers.TreeComplete
namespace ReachabilityPreservers.Network
open Finset FM
open scoped Classical
abbrev Edge (V : Type*) := V × V
abbrev Node (V : Type*) := Edge V × ℕ × V
inductive Var (V : Type*) where
  | cap (e : Edge V)
  | val (p : Edge V)
  | arc (p : Edge V) (i : ℕ) (e : Edge V)
  deriving DecidableEq

abbrev Table (V : Type*) := Var V → ℚ
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x : Table V}

def arcs (G : Graph V) := G.filter fun e => e.1 ≠ e.2
def nodes (Q : Graph V) (d : ℕ) := Q ×ˢ (range (d+1) ×ˢ (univ : Finset V))

def vars (G Q : Graph V) (d : ℕ) :=
  G.image Var.cap ∪ Q.image Var.val ∪
  (Q ×ˢ (range d ×ˢ (univ : Finset (Edge V)))).image (fun k => Var.arc k.1 k.2.1 k.2.2)

noncomputable def domain (G Q : Graph V) (d : ℕ) : Finset (Expr (Var V)) :=
  (vars G Q d).image fun v x => x v

def objective (G : Graph V) (x : Table V) := ∑ e ∈ G, x (.cap e)
def total (Q : Graph V) (x : Table V) := 2*(∑ p ∈ Q, x (.val p)) - (Q.card:ℚ)
def upper (p : Edge V) (x : Table V) := 1 - x (.val p)
def flow (G : Graph V) (x : Table V) (p : Edge V) (i : ℕ) (e : Edge V) :=
  if e.1 = e.2 ∨ e ∈ G then x (.arc p i e) else 0
def budget (G : Graph V) (d : ℕ) (k : Edge V × Edge V) (x : Table V) :=
  x (.cap k.2) - ∑ i ∈ range d, flow G x k.1 i k.2
def incoming (G : Graph V) (x : Table V) (p : Edge V) (i : ℕ) (u : V) :=
  if i = 0 then (if u = p.1 then x (.val p) else 0) else
    ∑ v, flow G x p (i-1) (v,u)
def outgoing (G : Graph V) (d : ℕ) (x : Table V) (p : Edge V) (i : ℕ) (u : V) :=
  if i = d then (if u = p.2 then x (.val p) else 0) else
    ∑ v, flow G x p i (u,v)
def balance (G : Graph V) (d : ℕ) (k : Node V) (x : Table V) :=
  incoming G x k.1 k.2.1 k.2.2 - outgoing G d x k.1 k.2.1 k.2.2

noncomputable def rows (G Q : Graph V) (d : ℕ) :=
  {total Q} ∪ (Q.image upper ∪ ((Q ×ˢ arcs G).image (budget G d) ∪
    ((nodes Q d).image (balance G d) ∪
     (nodes Q d).image (fun k x => -balance G d k x))))

structure Valid (G Q : Graph V) (d : ℕ) (x : Table V) : Prop where
  pos : ∀ v ∈ vars G Q d, 0 ≤ x v
  target : 0 ≤ total Q x
  unit : ∀ p ∈ Q, 0 ≤ upper p x
  paid : ∀ k ∈ Q ×ˢ arcs G, 0 ≤ budget G d k x
  eq : ∀ k ∈ nodes Q d, balance G d k x = 0

theorem domain_iff : Sat (domain G Q d) x ↔ ∀ v ∈ vars G Q d, 0 ≤ x v := by
  simp only [Sat,domain,forall_mem_image]

theorem valid_iff : Valid G Q d x ↔ Sat (domain G Q d) x ∧ Sat (rows G Q d) x := by
  rw [domain_iff]
  simp only [Sat,rows,mem_union,or_imp,forall_and,forall_mem_image,forall_eq,mem_singleton,
    neg_nonneg]
  constructor
  · intro h
    exact ⟨h.pos,h.target,h.unit,h.paid,fun k m => (h.eq k m).ge,fun k m => (h.eq k m).le⟩
  rintro ⟨a,b,c,e,f,g⟩
  exact ⟨a,b,c,e,fun k m => le_antisymm (@g k m) (@f k m)⟩

theorem cap_mem (Q : Graph V) (d : ℕ) {e} (m : e ∈ G) : Var.cap e ∈ vars G Q d :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ m))

theorem val_mem (G : Graph V) (d : ℕ) {p} (m : p ∈ Q) : Var.val p ∈ vars G Q d :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ m))

theorem arc_mem (G : Graph V) {p} (m : p ∈ Q) {i} (l : i < d) (e : Edge V) :
    Var.arc p i e ∈ vars G Q d :=
  mem_union_right _ (mem_image.mpr ⟨(p,i,e),mem_product.mpr
    ⟨m,mem_product.mpr ⟨mem_range.mpr l,mem_univ _⟩⟩,rfl⟩)

omit [Fintype V] in
theorem flow_aff (G : Graph V) (p : Edge V) (i) (e) : Aff (fun x => flow G x p i e) := by
  by_cases h : e.1 = e.2 ∨ e ∈ G
  · simp only [flow,h,↓reduceIte]; exact coord _
  simp only [flow,h,↓reduceIte]; exact const _

theorem bal_aff (G : Graph V) (d : ℕ) (k : Node V) : Aff (balance G d k) := by
  apply Aff.sub
  · by_cases h : k.2.1 = 0
    · by_cases e : k.2.2 = k.1.1 <;> simp only [incoming,h,e,↓reduceIte]
      · exact coord _
      exact const _
    simp only [incoming,h,↓reduceIte]
    exact sigma _ _ (fun _ _ => flow_aff _ _ _ _)
  by_cases h : k.2.1 = d
  · by_cases e : k.2.2 = k.1.2 <;> simp only [outgoing,h,e,↓reduceIte]
    · exact coord _
    exact const _
  simp only [outgoing,h,↓reduceIte]
  exact sigma _ _ (fun _ _ => flow_aff _ _ _ _)

theorem rows_aff (G Q : Graph V) (d : ℕ) : ∀ r ∈ rows G Q d, Aff r := by
  simp only [rows,mem_union,or_imp,forall_and,forall_mem_image,mem_singleton,forall_eq]
  refine ⟨?_,fun _ _ => (const _).sub (coord _),?_,fun _ _ => bal_aff _ _ _,?_⟩
  · exact ((sigma Q (fun p x => x (Var.val p)) fun _ _ => coord _).times _).sub (const _)
  · intro k _
    exact (coord _).sub (sigma (range d) (fun i x => flow G x k.1 i k.2) fun _ _ => flow_aff _ _ _ _)
  intro k _
  simpa using (bal_aff G d k).times (-1)
end ReachabilityPreservers.Network
