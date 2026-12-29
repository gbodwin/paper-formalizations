import SubsetFT.Landmarks
namespace SubsetFT
open Std Scale

theorem bundle {I α : Type} (xs : List I) (F : I → List α → Prop) (m : Nat)
    (each : ∀ i, ∃ l, l.length ≤ m ∧ F i l) :
    ∃ L : List α, L.length ≤ xs.length*m ∧ ∀ i, i ∈ xs → ∃ l, l ⊆ L ∧ F i l := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i xs ih =>
    obtain ⟨L,h,k⟩ := ih
    obtain ⟨l,ll,hl⟩ := each i
    refine ⟨l ++ L,by rw [List.length_append,List.length_cons,Nat.succ_mul]; omega,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|jmem
    · exact ⟨l,fun _ he => List.mem_append_left _ he,hl⟩
    obtain ⟨r,sub,hr⟩ := k j jmem
    exact ⟨r,fun _ he => List.mem_append_right _ (sub he),hr⟩

variable {n L : Nat} {s t : Fin n} {f : Fault n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G : Rel n} {w : Cost n A}

def Base (G : Rel n) (w : Cost n A) (s : Fin n) (l : Edges n) :=
  (∃ T, Out G T w s ∧ ∀ x y, T x y → (x,y) ∈ l) ∧
  (∃ R, InTree G R w s ∧ ∀ x y, R x y → (x,y) ∈ l)

theorem bothTrees (pos : Positive G w) (s : Fin n) :
    ∃ l : Edges n, l.length ≤ 2*n ∧ Base G w s l := by
  obtain ⟨p,h⟩ := makeTree pos s
  obtain ⟨q,k⟩ := makeReverse pos s
  refine ⟨(List.finRange n).map (fun v => (p v,v)) ++ (List.finRange n).map
    (fun u => (u,q u)),by simp; omega,⟨_,h,?_⟩,⟨_,k,?_⟩⟩
  · rintro x y ⟨_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩)
  · rintro x y ⟨_,rfl⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)

def ShortOK (dir : Bool) (G : Rel n) (w : Cost n A) (L : Nat) (s t : Fin n) (D : Edges n) :=
  ∀ f, General dir f → (∃ a, Cheap G w s t L f a) → Supports G w s t f D

theorem shared (pos : Positive G w) (ord : Forward G) (U : Hit.V n) (L : Nat) :
    ∃ D : Edges n, D.length ≤ U.length*U.length*(4*L) + U.length*(2*n) ∧
      ∀ s t, s ∈ U → t ∈ U → ShortOK true G w L s t D := by
  obtain ⟨B,len,h⟩ := bundle U (Base G w) (2*n) (bothTrees pos)
  let F := fun (p : Fin n × Fin n) (M : Edges n) =>
    p.1 ∈ U → p.2 ∈ U → ShortOK true G w L p.1 p.2 (M ++ B)
  have each : ∀ i, ∃ M : Edges n, M.length ≤ 4*L ∧ F i M := by
    rintro ⟨s,t⟩
    by_cases mem : s ∈ U ∧ t ∈ U
    · obtain ⟨_,sl,⟨T,out,ct⟩,_⟩ := h s mem.1
      obtain ⟨_,tl,_,⟨R,back,cr⟩⟩ := h t mem.2
      obtain ⟨M,l,a⟩ := short_stage pos out back ord (fun x y e => sl (ct x y e))
        (fun x y e => tl (cr x y e)) L (faults n)
      exact ⟨M,l,fun _ _ f hf => a f (allFaults f) hf⟩
    · exact ⟨[],Nat.zero_le _,fun hs ht => False.elim (mem ⟨hs,ht⟩)⟩
  obtain ⟨M,l,j⟩ := bundle (cross U U) F _ each
  rw [cross_len] at l
  refine ⟨M ++ B,by rw [List.length_append]; omega,?_⟩
  intro s t hs ht f hf cheap
  obtain ⟨m,sub,k⟩ := j (s,t) (cross_mem.mpr ⟨hs,ht⟩)
  apply (k hs ht f hf cheap).more
  intro e he
  exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun x => sub x) id)

theorem extend {dir : Bool} {D : Edges n} {U : Hit.V n} (split : Splits G w L U)
    (localOK : ∀ s t, s ∈ U → t ∈ U → ShortOK dir G (refineCost w) L s t D)
    (hf : General dir f) (hs : s ∈ U) (ht : t ∈ U) {a}
    (h : Best (cut G f) (refineCost w) s t a) :
    Within (cut (keep G D) f) (refineCost w) s t a := by
  generalize eq : a.hops = m
  induction m using Nat.strongRecOn generalizing s t a with
  | ind m ih =>
    by_cases small : a.hops ≤ L
    · obtain ⟨d,len,q⟩ := support h.1
      exact localOK s t hs ht f hf ⟨a,h,d,len ▸ small,q⟩ a ⟨_,h.1,le_refl _⟩
    obtain ⟨x,hx,_,_,b,c,p,q,rfl,hb,hc⟩ := split h (Nat.lt_of_not_ge small)
    obtain ⟨b',p',le⟩ := ih _ (show b.hops < m by omega) hs hx (h.left p q) rfl
    obtain ⟨c',q',le'⟩ := ih _ (show c.hops < m by omega) hx ht (h.right p q) rfl
    exact ⟨_,p'.append q',le_trans ((shift _ _ _).mpr le) (leftShift.mpr le')⟩

theorem dag_given_split (nn : Nonnegative G w) (ord : Forward G) {U : Hit.V n}
    (split : Splits G w L U) :
    ∃ H, AtMost true H (U.length*U.length*(4*L) + U.length*(2*n)) ∧
      Preserves G H w (productPairs U U) (General true) := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  obtain ⟨D,len,k⟩ := shared pos ord U L
  refine ⟨keep G D,⟨D,fun _ _ e => .inl e.2,len⟩,
    Preserves.drop (preserves_of_route (fun _ _ e => e.1) ?_)⟩
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,p,le⟩
  obtain ⟨a,h⟩ := shortest (fun _ _ e => pos e.1) p
  obtain ⟨z,q,l⟩ := extend split k hf hs ht h
  exact ⟨_,q,le_trans l (le_trans (h.2 p) le)⟩
end SubsetFT
