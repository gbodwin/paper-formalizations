import AlignPairs
namespace DynamicSpanners.Align
open Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def runMap (E : ℕ → V × V) (S : Finset V) : ℕ → ClusterMap V
  | 0 => ⟨fun _ => none,∅⟩
  | i+1 => rewriteAt (graph E i) S (E i) (runMap E S i)

theorem runMap_eq (E : ℕ → V × V) (S : Finset V) (i : ℕ) :
    runMap E S i = full (graph E i) S := by
  induction i with
  | zero =>
    simp only [runMap,full,ClusterMap.mk.injEq]
    exact ⟨funext fun v => ((free _ _ _).mpr (by simp [graph,nbr])).symm,by simp [directory,graph]⟩
  | succ i ih => rw [runMap,ih,graph,rewrite_ok]

def byHead (r : ClusterMap V) (v : V) (j : Option V) :=
  (r.rows.filter fun p => p.1=v ∧ p.2.1=j).image fun p => p.2.2

def byPair (r : ClusterMap V) (i j : Option V) : Graph V :=
  (r.rows.filter fun p => r.tag p.1=i ∧ p.2.1=j).image fun p => (p.2.2,p.1)

def member (r : ClusterMap V) (i j : Option V) (u v : V) : Bool :=
  decide (r.tag v=i) && decide ((v,j,u) ∈ r.rows)

omit [Fintype V] in
theorem entry (r : ClusterMap V) (j : Option V) (u v : V) :
    u ∈ byHead r v j ↔ (v,j,u) ∈ r.rows := by
  simp [byHead]

omit [Fintype V] in
theorem pair (r : ClusterMap V) (i j : Option V) (u v : V) :
    (u,v) ∈ byPair r i j ↔ r.tag v=i ∧ (v,j,u) ∈ r.rows := by
  simp [byPair]
  grind

omit [Fintype V] in
theorem read_pair (r : ClusterMap V) (i j : Option V) (u v : V) :
    member r i j u v = true ↔ (u,v) ∈ byPair r i j := by
  simp [member,pair]

def billMap (G : Graph V) (e : V × V) (S : Finset V) (r : ClusterMap V) :=
  let H := flip G e
  let c := recode H S e r.tag
  let a := scan G e.1 e.2
  let b := scan H e.1 e.2
  6 + a.card + b.card + (directory r.tag a).card + (directory c b).card

theorem payMap {G : Graph V} {e : V × V} {D : ℕ} (a : Degree G D) (b : Degree (flip G e) D)
    (S : Finset V) (r : ClusterMap V) : billMap G e S r ≤ 6 + 8*D := by
  have l := scan_size a e.1 e.2
  have t := scan_size b e.1 e.2
  have size (c : V → Option V) (W : Graph V) : (directory c W).card ≤ W.card := card_image_le
  have u := size r.tag (scan G e.1 e.2)
  have v := size (recode (flip G e) S e r.tag) (scan (flip G e) e.1 e.2)
  dsimp only [billMap]
  omega

/-- The source orders the keys as head then tail. Both free labels are included.
The pair query uses one tag read and one incoming record membership test. -/
theorem lemma31 (E : ℕ → V × V) (S : Finset V) (t : ℕ) :
    let G := graph E t
    let r := runMap E S t
    r.tag = color G S ∧
    (∀ u v j, u ∈ byHead r v j ↔ (u,v) ∈ G ∧ color G S u=j) ∧
    (∀ u v i j, (u,v) ∈ byPair r i j ↔ (u,v) ∈ G ∧ color G S u=j ∧ color G S v=i) ∧
    (∀ u v i j, member r i j u v = true ↔ (u,v) ∈ byPair r i j) ∧
    (∀ D, Degree G D → Degree (graph E (t+1)) D → billMap G (E t) S r ≤ 6+8*D) := by
  dsimp only
  rw [runMap_eq]
  refine ⟨rfl,?_,?_,fun _ _ _ _ => read_pair ..,fun _ a b => payMap a b _ _⟩
  · intro u v j
    rw [entry]
    exact listed
  · intro u v i j
    rw [pair]
    simp only [full,listed]
    grind

end DynamicSpanners.Align
