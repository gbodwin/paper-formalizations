import VFTEmulators.CoverSize
namespace VFTEmulators.Dual
open Finset
noncomputable section
abbrev Key (V : Type*) := V × Sym2 V × V
abbrev Table (V : Type*) := List (Key V × ℕ)
variable {V : Type*} [DecidableEq V] {x y : V} {e : Sym2 V}
    {b k : ℕ} {h : List (Sym2 V)}

def get (T : Table V) (z : Key V) :=
  ((T.filterMap fun p => if p.1 = z then some p.2 else none).head?).getD 0

def extendCount (h : List (Sym2 V)) (b : ℕ) (T : Table V) (z : Key V) :=
  ∑ i : Fin b, match (incidentList h z.1)[bucket b h z.1 z.2.1*b+i.val]? with
    | none => 0
    | some a => get T (nextVertex z.1 a,a,z.2.2)

variable [Fintype V]

omit [DecidableEq V] in
local instance edgeType : Fintype (Sym2 V) :=
  Fintype.ofSurjective (fun p : V × V => s(p.1,p.2)) (fun e => ⟨orientation e,orient_eq e⟩)


def materialize (f : Key V → ℕ) : Table V := univ.toList.map fun z => (z,f z)

theorem get_table (f : Key V → ℕ) (z : Key V) :
    get (materialize f) z = f z := by
  let L := (materialize f).filterMap fun p => if p.1 = z then some p.2 else none
  have m : f z ∈ L := List.mem_filterMap.mpr ⟨(z,f z),
    List.mem_map.mpr ⟨z,by simp,rfl⟩,by simp⟩
  change L.head?.getD 0 = _
  cases eq : L.head? with
  | none => rw [List.head?_eq_none_iff.mp eq] at m; contradiction
  | some n =>
    obtain ⟨p,mem,he⟩ := List.mem_filterMap.mp (show n ∈ L from List.mem_of_mem_head? eq)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    simp at he
    exact he.2.symm.trans (congrArg f he.1)

def layers (h : List (Sym2 V)) (b q : ℕ) : ℕ → Table V
  | 0 => materialize fun z => if z.1 = z.2.2 then b^q else 0
  | t+1 => let prev := layers h b q t
           materialize (extendCount h b prev)

theorem layers_size (h : List (Sym2 V)) (b q t : ℕ) :
    (layers h b q t).length = Fintype.card (Key V) := by
  cases t <;> simp [layers,materialize]

theorem layers_count (h : List (Sym2 V)) (b q t : ℕ) (x : V) (e : Sym2 V) (y : V) :
    get (layers h b q t) (x,e,y) =
      ∑ u : Fin (t+q) → Fin b, if visit h b x e ((List.ofFn u).take t) = some y then 1 else 0 := by
  induction t generalizing x e with
  | zero =>
    rw [layers,get_table]
    simp [visit]
  | succ t ih =>
    rw [layers,get_table,extendCount,Nat.succ_add]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+q+1) => Fin b)),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [List.ofFn_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,
      Fin.cons_succ,List.take_succ_cons,visit_step]
    cases eq : (incidentList h x)[bucket b h x e*b+i.val]? with
    | none => simp
    | some a => simpa using ih (nextVertex x a) a

theorem padded (h : List (Sym2 V)) (b k : ℕ) (i : Fin k) (x : V) (e : Sym2 V) (y : V) :
    get (layers h b (k-1-i.val) i.val) (x,e,y) =
      ∑ u : Fin (k-1) → Fin b, if visit h b x e ((List.ofFn u).take i.val) = some y then 1 else 0 := by
  rw [layers_count,show i.val+(k-1-i.val) = k-1 by omega]

def dp (h : List (Sym2 V)) (b k : ℕ) (p : V × V) :=
  ∑ e ∈ h.toFinset, ∑ a : Bool, ∑ i : Fin k,
    if (directed e a).1 = p.1 then
      get (layers h b (k-1-i.val) i.val) ((directed e a).2,e,p.2)
    else 0

end
end VFTEmulators.Dual
