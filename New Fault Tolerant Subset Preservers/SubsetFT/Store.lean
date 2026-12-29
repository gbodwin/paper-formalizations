import SubsetFT.Branch
namespace SubsetFT
open Std Scale
variable {n L : Nat} {s t : Fin n} {f : Fault n} {p : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G R : Rel n} {w : Cost n A}

def height (n : Nat) := n.log2+1

theorem rareList (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n) (v : Fin n) :
    ∃ D : List (Fin n), D.length = height n ∧ ∀ x, Rare G w s p x v → x ∈ D := by
  classical
  have pick : ∀ i : Fin (height n), ∃ x, ∀ y, Rare G w s p y v →
      tier G w s p y = i.val → x = y := by
    intro i
    by_cases h : ∃ y, Rare G w s p y v ∧ tier G w s p y = i.val
    · obtain ⟨y,k,e⟩ := h
      exact ⟨y,fun z j l => rare_unique k j (e.trans l.symm)⟩
    · exact ⟨v,fun y k e => False.elim (h ⟨_,k,e⟩)⟩
  refine ⟨(List.finRange (height n)).map (fun i => Classical.choose (pick i)),by simp,?_⟩
  intro x h
  let i : Fin (height n) := ⟨_,tier_bound h.1⟩
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,Classical.choose_spec (pick i) x h rfl⟩

def Off (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (v : Fin n) (f : Fault n) := ∃ x, f = .vertex x ∧ Rare G w s p x v

def Stock (G : Rel n) (w : Cost n A) (s : Fin n) (D : Edges n) :=
  ∃ p, Out G (tree G p) w s ∧ (∀ x y, tree G p x y → (x,y) ∈ D) ∧
    ∀ f, ∃ q, Out (cut G f) (tree (cut G f) q) w s ∧
      ∀ v, Off G w s p v f → (q v,v) ∈ D

theorem stock (pos : Positive G w) (s : Fin n) :
    ∃ D : Edges n, D.length ≤ n*(height n + 1) ∧ Stock G w s D := by
  obtain ⟨p,out⟩ := makeTree pos s
  have trees := fun f => makeTree (G := cut G f) (w := w) (fun _ _ e => pos e.1) s
  let q := fun f => Classical.choose (trees f)
  let F := fun (v : Fin n) (D : Edges n) => (p v,v) ∈ D ∧
    ∀ f, Off G w s p v f → (q f v,v) ∈ D
  have each : ∀ v, ∃ D : Edges n, D.length ≤ height n+1 ∧ F v D := by
    intro v
    obtain ⟨M,len,k⟩ := rareList G w s p v
    refine ⟨(p v,v) :: M.map (fun x => (q (.vertex x) v,v)),by simp [len],List.mem_cons_self,?_⟩
    rintro f ⟨x,rfl,r⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,k x r,rfl⟩)
  obtain ⟨D,len,h⟩ := bundle (List.finRange n) F _ each
  rw [List.length_finRange] at len
  refine ⟨D,len,p,out,?_,?_⟩
  · rintro x y ⟨_,rfl⟩
    obtain ⟨_,sub,k,_⟩ := h y (List.mem_finRange _)
    exact sub k
  · intro f
    refine ⟨q f,Classical.choose_spec (trees f),?_⟩
    intro v a
    obtain ⟨_,sub,_,k⟩ := h v (List.mem_finRange _)
    exact sub (k f a)

def Trouble (D : Edges n) := D.flatMap fun e =>
  [Fault.vertex e.1,Fault.vertex e.2,Fault.pair e.1 e.2,Fault.pair e.2 e.1]

theorem trouble_len (D : Edges n) : (Trouble D).length = 4*D.length := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    unfold Trouble at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp; omega

theorem safe {D : Edges n} (hf : General false f) (h : f ∉ Trouble D)
    {a b} (e : (a,b) ∈ D) : live f a b := by
  have ok : f ∉ [Fault.vertex a,Fault.vertex b,Fault.pair a b,Fault.pair b a] :=
    fun k => h (List.mem_flatMap.mpr ⟨_,e,k⟩)
  cases f <;> simp [General,single,live] at * <;> grind

theorem regular {B : Edges n} (pos : Positive G w) (simple : ∀ a, ¬ G a a)
    (sym : MetricSymm G w) (out : Out G (tree G p) w s) (back : InTree G R w t)
    (ct : ∀ x y, tree G p x y → (x,y) ∈ B) (cr : ∀ x y, R x y → (x,y) ∈ B)
    (patch : ∀ f, ∃ q, Out (cut G f) (tree (cut G f) q) w s ∧
      ∀ v, Off G w s p v f → (q v,v) ∈ B)
    (f : Fault n) : ∃ e, ¬Off G w s p t f → Supports G w s t f (e::B) := by
  classical
  by_cases yes : ¬Off G w s p t f
  · by_cases h : Relevant G (tree G p) w s t f
    · obtain ⟨q,hq,store⟩ := patch f
      have hp : ∀ v, Hard G (tree G p) R w s t f v → (q v,v) ∈ B := by
        intro v k
        obtain ⟨x,rfl⟩ := hardVertex pos out back simple (d := false) ⟨by simp,fun _ => sym⟩ k
        exact store v ⟨x,rfl,(charge pos sym out back k).resolve_right (fun r => yes ⟨x,rfl,r⟩)⟩
      obtain ⟨e,he⟩ := repair out back pos ct cr h hp hq
      exact ⟨e,fun _ => he⟩
    · refine ⟨(s,s),?_⟩
      rintro _ b ⟨d,z,k⟩
      have via : Via G (tree G p) w s t f := Classical.byContradiction (fun hn => h ⟨⟨_,z⟩,hn⟩)
      obtain ⟨_,r,hc⟩ := via.route z out.1 (L := (s,s)::B)
        (fun x y e => List.mem_cons_of_mem _ (ct x y e))
      exact ⟨_,r,le_trans hc k⟩
  · exact ⟨(s,s),fun k => False.elim (yes k)⟩
end SubsetFT
