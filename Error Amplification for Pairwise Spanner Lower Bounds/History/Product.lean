import Extension.Pad
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}

abbrev side (m u : ℕ) := Clique.Side m × Fin u
abbrev all (m u : ℕ) := (univ : Finset (side m u))
abbrev Tiny (m k : ℕ) := Node (univ : Finset (Clique.Side m)) k
abbrev Big (m u k : ℕ) := Node (all m u) k
def bip (m u : ℕ) : SimpleGraph (side m u) :=
  SimpleGraph.comap Prod.fst (Clique.base m)
abbrev large (m u k : ℕ) := graph (bip m u) (all m u) k
abbrev small (m k : ℕ) := graph (Clique.base m) univ k

/-- Parter's enlarged first output alphabet, reflected at the last input.
The other coordinates have a fixed extra digit. -/
def tag [NeZero u] (a b : Fin u) (i : Fin k) (x : Clique.Side m) : side m u :=
  (x, if x.2 = 0 then (if i.val+1=k then a else 0)
    else (if i.val=0 then b else 0))

variable [NeZero u]
def liftWord (a b : Fin u) (z : Fin k → (univ : Finset (Clique.Side m))) :
    Fin k → all m u := fun i => ⟨tag a b i (z i).val,mem_univ _⟩

def liftCtx (a b : Fin u) {i : Fin k} (c : Context (univ : Finset (Clique.Side m)) i) :
    Context (all m u) i := fun j => ⟨tag a b j.val (c j).val,mem_univ _⟩

def expand (a b : Fin u) (w : Tiny m k) : Big m u k := by
  refine ⟨(w.val.1,fun i => tag a b i (w.val.2 i)),?_⟩
  rcases w.property with ⟨i,c,v,e⟩|⟨d,z,e⟩
  · refine Or.inl ⟨i,liftCtx a b c,tag a b i v,?_⟩
    rw [e]
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j = i
    · subst j; simp [fill]
    · simp [fill,h,liftCtx]
  · exact Or.inr ⟨d,liftWord a b z,by rw [e]; rfl⟩

lemma port_eq (a b : Fin u) (d : Fin (k*k)) (z : Fin k → (univ : Finset (Clique.Side m))) :
    expand a b (port d z) = port d (liftWord a b z) := rfl

lemma copy_eq (a b : Fin u) (i : Fin k) (c : Context (univ : Finset (Clique.Side m)) i)
    (x : Clique.Side m) :
    expand a b (copy i c x) = copy i (liftCtx a b c) (tag a b i x) := by
  refine node_ext rfl ?_
  intro j
  change tag a b j ((lay _ _).x (copy i c x) j) = _
  by_cases h : j = i
  · subst j; rw [copy_x,copy_x]
  · rw [copy_off _ _ _ _ h,copy_off _ _ _ _ h]; rfl

lemma link (a b : Fin u) {w z : Tiny m k} (h : Link (Clique.base m) univ k w z) :
    (large m u k).Adj (expand a b w) (expand a b z) := by
  rcases h with ⟨y,i,j,eq,rfl,rfl⟩|⟨i,c,x,y,adj,rfl,rfl⟩
  · rw [port_eq,port_eq]
    refine (fromRel_adj ..).mpr ⟨?_,Or.inl (Or.inl ⟨_,_,_,eq,rfl,rfl⟩)⟩
    intro e
    have : i.val = j.val := congrArg (lay _ _).level e
    omega
  · rw [copy_eq,copy_eq]
    exact copy_adj i _ adj

abbrev Ground (m u k : ℕ) [NeZero u] :=
  Set.range (fun z : Fin u × Fin u × Tiny m k => expand z.1 z.2.1 z.2.2)
abbrev net (m u k : ℕ) [NeZero u] := (large m u k).induce (Ground m u k)
def embed (a b : Fin u) : small m k →g net m u k where
  toFun w := ⟨expand a b w,⟨(a,b,w),rfl⟩⟩
  map_rel' h := by
    rcases ((fromRel_adj ..).mp h).2 with e|e
    · exact link a b e
    · exact (link a b e).symm

def volume (k : ℕ) := (k+k*k)*2^k

lemma order : Fintype.card (Ground m u k) ≤ volume k * u^2 * m^k := by
  have h := Fintype.card_le_of_surjective _ (Set.rangeFactorization_surjective
    (f := fun z : Fin u × Fin u × Tiny m k => expand z.1 z.2.1 z.2.2))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  apply h.trans
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ node_bound))
  simp only [card_univ,Clique.Side,Fintype.card_prod,Fintype.card_fin]
  cases k with
  | zero => simp [volume]
  | succ k =>
    rw [Nat.add_sub_cancel,← pow_succ]
    unfold volume
    simp only [mul_pow]; exact le_of_eq (by ring)
end
end History
