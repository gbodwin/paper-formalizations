import ReachabilityPreservers.Extract
namespace ReachabilityPreservers.Network
open FM Run Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

@[simp] theorem prodmem {A B : Type*} {a : List A} {b : List B} {p : A × B} :
    p ∈ a.product b ↔ p.1 ∈ a ∧ p.2 ∈ b := by cases p;exact List.mem_product

def edges (G : Graph V) :=
  let l := (univ : Finset V).sort
  (l.product l).filter fun e => decide (e ∈ G)

@[simp] theorem mem_edges {G : Graph V} {e} : e ∈ edges G ↔ e ∈ G := by simp [edges]

def layers (Q : Graph V) (d : ℕ) :=
  (edges Q).product ((List.range (d+1)).product (univ : Finset V).sort)

@[simp] theorem mem_layers {Q : Graph V} {d k} : k ∈ layers Q d ↔ k ∈ nodes Q d := by
  simp [layers,nodes]

def keys (G Q : Graph V) (d : ℕ) :=
  ((edges Q).product ((List.range d).product (edges univ))).map
    (fun k => Var.arc k.1 k.2.1 k.2.2) ++
    (edges Q).map Var.val ++ (edges G).map Var.cap

theorem keyset (G Q : Graph V) (d : ℕ) : (keys G Q d).toFinset = vars G Q d := by
  ext v
  cases v <;> simp [keys,vars]

inductive Tag (V : Type*) where
  | half
  | unit (p : Edge V)
  | cost (k : Edge V × Edge V)
  | supply (k : Node V)
  | demand (k : Node V)
  deriving DecidableEq

def labels (G Q : Graph V) (d : ℕ) :=
  [.half] ++ (edges Q).map Tag.unit ++
  ((edges Q).product (edges (arcs G))).map Tag.cost ++
  (layers Q d).map Tag.supply ++ (layers Q d).map Tag.demand

def constraint (G Q : Graph V) (d : ℕ) : Tag V → Expr (Var V)
  | .half => total Q
  | .unit p => upper p
  | .cost k => budget G d k
  | .supply k => balance G d k
  | .demand k => fun x => -balance G d k x

def program (G Q : Graph V) (d : ℕ) : Problem (Var V) (Tag V) :=
  ⟨keys G Q d,(keys G Q d).map fun v x => x v,labels G Q d,constraint G Q d,objective G⟩

variable {G Q : Graph V} {d : ℕ} {x y : Table V}

theorem domain_ok : (program G Q d).domOK x ↔ Sat (domain G Q d) x := by
  rw [domain_iff,← keyset]
  simp [Problem.domOK,program]

theorem labels_ok {f : Expr (Var V)} :
    (∃ t ∈ labels G Q d, constraint G Q d t = f) ↔ f ∈ rows G Q d := by
  simp only [labels,rows,List.mem_append,List.mem_singleton,List.mem_map,mem_union,
    mem_singleton,mem_image,prodmem,mem_edges,mem_layers,mem_product]
  constructor
  · rintro ⟨t,((((rfl|⟨p,m,rfl⟩)|⟨k,m,rfl⟩)|⟨k,m,rfl⟩)|⟨k,m,rfl⟩),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨p,m,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k,m,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,m,rfl⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k,m,rfl⟩)))
  rintro (rfl|⟨p,m,rfl⟩|⟨k,m,rfl⟩|⟨k,m,rfl⟩|⟨k,m,rfl⟩)
  · exact ⟨.half,by simp,rfl⟩
  · exact ⟨.unit p,by simp [m],rfl⟩
  · exact ⟨.cost k,by simp [m],rfl⟩
  · exact ⟨.supply k,by simp [m],rfl⟩
  exact ⟨.demand k,by simp [m],rfl⟩

theorem feasible_iff : (program G Q d).feasible x ↔ Valid G Q d x := by
  rw [valid_iff,Problem.feasible,domain_ok]
  apply and_congr_right
  intro _
  constructor
  · intro h f m
    obtain ⟨t,k,rfl⟩ := labels_ok.mpr m
    exact h t k
  intro h t k
  exact h _ (labels_ok.mp ⟨t,k,rfl⟩)
end ReachabilityPreservers.Network
