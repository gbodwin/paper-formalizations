import EpicFail.FourSearch
namespace EpicFail.Search.Segments
open EpicFail.Cover
variable {V : Type*} [LinearOrder V] {J : Edges V} {xs : List V}
  {u v : V} {t k : ℕ} {L : List (Sym2 V)}

/-- In Algorithm 2 the terminals correspond to a missing input edge.
The guard then leaves every candidate search unchanged. -/
theorem missing (no : s(u,v) ∉ J) (sub : L.toFinset ⊆ J) :
    L.findSome? (candidate (J \ L.toFinset) xs u v k) =
    L.findSome? (raw (J \ L.toFinset) xs u v k) := by
  generalize J \ L.toFinset = G
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.toFinset_cons,Finset.insert_subset_iff] at sub
    have ne : e ≠ s(u,v) := fun eq => no (eq ▸ sub.1)
    simp only [List.findSome?_cons,candidate,ne,↓reduceIte]
    rw [ih sub.2]

/-- Instrument exactly the four constituent searches, counting table
inspections as in Search.bfsC. List and finite-set operations are separate. -/
def scans (G : Edges V) (xs : List V) (u v : V) (k : ℕ) (e : Sym2 V) :
    Meter (Option (List V)) :=
  let (x,y) := ends e
  if e = s(u,v) then (none,0) else
    let a := bfsC G xs u x k
    let b := bfsC G xs y v k
    let c := bfsC G xs u y k
    let d := bfsC G xs x v k
    (stitch k y a.1 b.1 <|> stitch k x c.1 d.1,a.2+b.2+c.2+d.2)

theorem scans_spec (G : Edges V) (xs : List V) (u v : V) (k : ℕ) (e : Sym2 V) :
    (scans G xs u v k e).1 = candidate G xs u v k e ∧
    (scans G xs u v k e).2 ≤ 4*bfsCost xs.length := by
  simp only [scans,candidate]
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  obtain ⟨a,la⟩ := bfs_spec G xs u (ends e).1 k
  obtain ⟨b,lb⟩ := bfs_spec G xs (ends e).2 v k
  obtain ⟨c,lc⟩ := bfs_spec G xs u (ends e).2 k
  obtain ⟨d,ld⟩ := bfs_spec G xs (ends e).1 v k
  exact ⟨by simp only [raw,orient,a,b,c,d],by dsimp only; omega⟩

def measured (J : Edges V) (xs : List V) (u v : V) (t k : ℕ) (L : List (Sym2 V)) :
    Meter (Option (List V × ℕ)) :=
  let G := J \ L.toFinset
  let r := bfsC G xs u v t
  match r.1 with
  | some a => (some (a,1),r.2)
  | none =>
    let b := firstHit (scans G xs u v k) L
    (b.1.map (fun a => (a,2)),r.2+b.2)

theorem inspections (J : Edges V) (xs : List V) (u v : V) (t k : ℕ) (L : List (Sym2 V)) :
    (measured J xs u v t k L).1 = four J xs u v t k L ∧
    (measured J xs u v t k L).2 ≤ (4*L.length+1)*bfsCost xs.length := by
  obtain ⟨eq,le⟩ := bfs_spec (J \ L.toFinset) xs u v t
  obtain ⟨same,cap⟩ := first_spec (scans_spec (J \ L.toFinset) xs u v k) L
  simp only [measured,four,eq,add_mul,one_mul]
  cases search (J \ L.toFinset) xs u v t with
  | some a => exact ⟨rfl,le.trans (Nat.le_add_left _ _)⟩
  | none =>
    rw [mul_comm 4 L.length,mul_assoc]
    exact ⟨by simp only [same],by dsimp only; omega⟩

end EpicFail.Search.Segments
