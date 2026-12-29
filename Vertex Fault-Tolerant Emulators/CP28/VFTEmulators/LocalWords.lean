import VFTEmulators.LengthScreen
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] {d j b : ℕ} {g h : List (Sym2 V)}

def decode (g : List (Sym2 V)) (b : ℕ) : V → V → List (Fin b) → List V
  | _, _, [] => []
  | x, y, i :: is =>
    let a := ((incidentList g y)[bucket b g y s(x,y)*b+i.val]?).getD s(x,y)
    let z := nextVertex y a
    z :: decode g b y z is

theorem spell (hb : 0 < b) (pre : h <+: g) (x y : V) (p : List V)
    (walk : (x::y::p).IsChain (Adj h.toFinset)) (loc : localAt b h (x::y::p)) :
    ∃ word : List (Fin b), word.length = p.length ∧ decode g b x y word = p := by
  induction p generalizing x y with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons z p ih =>
    obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp walk
    have l : localAt b h (y::z::p) := by
      intro a c u v w eq
      exact loc (x::a) c u v w (congrArg (List.cons x) eq)
    obtain ⟨word,len,ok⟩ := ih y z rest l
    have m := List.mem_toFinset.mp adj.2
    have n := List.mem_toFinset.mp (List.isChain_cons_cons.mp rest).1.2
    have eq : bucket b g y s(x,y) = bucket b g y s(y,z) := by
      rw [bucket_stable pre m (by simp),bucket_stable pre n (by simp)]
      exact loc [] p x y z rfl
    let A := incidentList g y
    let u := A.idxOf s(y,z)
    let i : Fin b := ⟨u%b,Nat.mod_lt _ hb⟩
    have get : A[bucket b g y s(x,y)*b+i.val]? = some s(y,z) := by
      rw [eq]
      change A[u/b*b+u%b]? = _
      rw [mul_comm,add_comm,Nat.mod_add_div]
      exact List.getElem?_idxOf (incident_mem (pre.subset n) (by simp))
    refine ⟨i::word,by simp [len],?_⟩
    unfold A at get
    simp only [decode,get,Option.getD_some,next_pair,ok]

abbrev Word (V : Type) (b j : ℕ) := Sym2 V × Bool × (Fin j → Fin b)
def read (g : List (Sym2 V)) (q : Word V b j) :=
  let xy := directed q.1 q.2.1
  xy.1 :: xy.2 :: decode g b xy.1 xy.2 (List.ofFn q.2.2)

def pool (g : List (Sym2 V)) (b j : ℕ) : Finset (Word V b j) := g.toFinset ×ˢ univ

theorem represent (hb : 0 < b) (pre : h <+: g) (p : List.Vector V (j+2))
    (walk : p.toList.IsChain (Adj h.toFinset)) (loc : localAt b h p.toList) :
    p.toList ∈ (pool g b j).image (read g) := by
  obtain ⟨xs,len⟩ := p
  obtain _|⟨x,_|⟨y,xs⟩⟩ := xs
  · simp at len
  · simp at len
  simp at len
  obtain ⟨u,sz,ok⟩ := spell hb pre x y xs walk loc
  obtain ⟨v,eq⟩ := word_exists u (sz.trans len)
  obtain ⟨dir,dirEq⟩ := dir_pair x y
  refine mem_image.mpr ⟨(s(x,y),dir,v),mem_product.mpr ⟨?_,mem_univ _⟩,?_⟩
  · exact List.mem_toFinset.mpr (pre.subset
      (List.mem_toFinset.mp (List.isChain_cons_cons.mp walk).1.2))
  simp [read,dirEq,eq,ok]

theorem inHistory (p : List V) (walk : p.IsChain (Adj h.toFinset)) :
    ∀ e ∈ chainEdges p, e ∈ h := by
  induction p with
  | nil => simp [chainEdges]
  | cons x p ih =>
    cases p with
    | nil => simp [chainEdges]
    | cons y p =>
      obtain ⟨a,w⟩ := List.isChain_cons_cons.mp walk
      intro e m
      rcases List.mem_cons.mp (show e ∈ s(x,y)::chainEdges (y::p) from m) with rfl|q
      · exact List.mem_toFinset.mp a.2
      exact ih w e q
end
end VFTEmulators.Length
