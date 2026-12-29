prelude
import Fill
namespace ExactOrder
open JointCover Fabric Host Traces Ports Transfer Moving Tree
variable {V : Type} {k B d n i r s ell : Nat} {F : List Addr} {p : Code Addr}

def Order (R : V → V → Prop) (n : Nat) :=
  ∃ vs : List V, vs.Nodup ∧ vs.length = n ∧ ∀ x, x ∈ vs ↔ ∃ y, R x y

def ExactRigid (n d s ell : Nat) :=
  ∀ (V : Type) [DecidableEq V] (R M : V → V → Prop),
    Order R n → Simple R n d → DegreeLC R 1 s 168 → Matching R M →
    ∀ x y, M x y → Survives R M ell x y

def nodes (F : List Addr) (gs : List (Gap Addr)) : List (Node Addr) :=
  (F.map fun e => .inl (e,false)) ++ (F.map fun e => .inl (e,true)) ++ gs.zipIdx.map Sum.inr

theorem enumerate (h : Family d B k F p) (hd : 0 < d) :
    Order (Adj (graph F d p) F) (count F d p) := by
  let gs := graph F d p
  refine ⟨nodes F gs,?_,?_,?_⟩
  · have hi : (gs.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    have hz : gs.zipIdx.Nodup := List.Pairwise.imp
      (fun _eq h => _eq (congrArg Prod.snd h)) (List.pairwise_map.mp hi)
    rw [nodes,List.nodup_append,List.nodup_append]
    refine ⟨⟨Grid.uniqMap h.distinct (by simp),Grid.uniqMap h.distinct (by simp),?_⟩,
      Grid.uniqMap hz (by simp),?_⟩
    · simp
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp only [List.mem_append,List.mem_map] at ha
      rcases ha with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp
  · simp only [nodes,List.length_append,List.length_map,List.length_zipIdx,count,Nat.mul_two]
    rfl
  · intro x
    have hx : x ∈ nodes F gs ↔ On gs F x := by
      constructor
      · intro hm
        simp only [nodes,List.mem_append,List.mem_map] at hm
        rcases hm with (⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨z,hz,rfl⟩
        · exact ⟨(e,false),he,mem_center.mpr rfl⟩
        · exact ⟨(e,true),he,mem_center.mpr rfl⟩
        · have hg := List.mem_map_of_mem (f := Prod.fst) hz
          rw [List.zipIdx_map_fst] at hg
          exact ⟨z.1.1,(Ports.active h.valid hg).1,mem_port.mpr ⟨hz,.inl rfl⟩⟩
      · rintro ⟨t,ht,hm⟩
        cases x with
        | inl a =>
          obtain rfl := mem_center.mp hm
          obtain ⟨e,i⟩ := a
          change e ∈ F at ht
          cases i <;> simp [nodes,ht]
        | inr z => exact List.mem_append.mpr (.inr (List.mem_map_of_mem (mem_port.mp hm).1))
    rw [hx]
    constructor
    · intro hv
      obtain ⟨ns,_,hl,ha⟩ := at_least h.distinct h.valid hv
      cases ns with
      | nil => simp at hl; omega
      | cons y ys => exact ⟨y,ha y (by simp)⟩
    · rintro ⟨y,hy⟩
      rcases hy.2 with ⟨t,ht,hv,_⟩|⟨t,ht,rfl,_⟩
      · exact ⟨t,ht,hv⟩
      · exact ⟨t,ht,mem_center.mpr rfl⟩

theorem instances (h : Family d B k F p) (hd : 1 < d) :
    Regular F (graph F d p) (count F d p) d (6*d) := by
  refine ⟨?_,fun _ => at_least h.distinct h.valid,?_⟩
  · obtain ⟨vs,_,hl,he⟩ := enumerate h (by omega)
    refine ⟨vs,Nat.le_of_eq hl,?_⟩
    intro x hx
    apply (he x).mpr
    obtain ⟨ns,_,hl',ha⟩ := at_least h.distinct h.valid hx
    cases ns with
    | nil => simp at hl'; omega
    | cons y ys => exact ⟨y,ha y (by simp)⟩
  · intro v
    obtain ⟨ns,hb,hs⟩ := at_most h.distinct h.valid v
    exact ⟨ns,by omega,hs⟩

theorem coordinate (h : Family d B k F p) {x y : Pin Addr} {l : List (Gap Addr)}
    (ht : Trail id x y l) (hs : l ⊆ graph F d p) :
    position B k x ≤ position B k y + l.length ∧ position B k y ≤ position B k x + l.length := by
  induction ht with
  | stay => simp
  | step e => exact h.lip e (hs (by simp))
  | flip _ ih => exact (ih hs).symm
  | join _ _ ih ij =>
    have h1 := ih (fun _ h => hs (List.mem_append_left _ h))
    have h2 := ij (fun _ h => hs (List.mem_append_right _ h))
    rw [List.length_append]
    omega

theorem exact_witness (hB : 0 < B) (hd : B+3 ≤ d)
    (hn : d^(2*(k+1)+2) ≤ n) (hs : 6*B+4 ≤ s) :
    ∃ (V : Type) (_ : DecidableEq V) (R M : V → V → Prop) (x y : V),
      Order R n ∧ Simple R n d ∧ DegreeLC R 1 s 168 ∧ Matching R M ∧ M x y ∧
      ∀ l, Survives R M l x y → B^k ≤ l := by
  obtain ⟨F,p,h,rfl⟩ := fill hB hd hn
  let gs := graph F d p
  have reg := instances h (by omega)
  refine ⟨Node Addr,inferInstance,Adj gs F,Fault F,.inl ([],false),.inl ([],true),
    enumerate h (by omega),simple_host reg,host_lc hs h.distinct h.valid (by omega) reg,
    matched gs F,⟨([],false),h.root,rfl,rfl⟩,?_⟩
  intro l hl
  obtain ⟨i,hi,hpath⟩ := after hl
  obtain ⟨w,hw,hb,hsub⟩ := project_safe hpath (mem_center.mpr rfl)
  have hh := (coordinate h hw (fun _ hz => hsub _ hz)).2
  exact Nat.le_trans (by simpa [position,base] using hh) (Nat.le_trans hb hi)

theorem floor_at_order (hB : 0 < B) (hd : B+3 ≤ d)
    (hn : d^(2*(k+1)+2) ≤ n) (hs : 6*B+4 ≤ s) (hr : ExactRigid n d s ell) :
    B^k ≤ ell := by
  obtain ⟨V,dec,R,M,x,y,ho,hg,hc,hm,hxy,h⟩ := exact_witness hB hd hn hs
  exact h ell (@hr V dec R M ho hg hc hm x y hxy)
end ExactOrder
