import Trip
namespace BH.Source
open BH.Sample
open BH.Chains (extend at_pos)

variable {V : Type} {G : Network V} {K : ℕ}

/-- A chain has K+1 copies of each vertex. The linking arc preserves the old cost. -/
def chain (G : Network V) (K : ℕ) : Network (V × Fin (K+1)) := fun u v w =>
  (u.1 = v.1 ∧ v.2.val = u.2.val+1 ∧ w=0) ∨
  (u.2.val=K ∧ v.2.val=0 ∧ G u.1 v.1 w)

def first (K : ℕ) (v : V) : V × Fin (K+1) := (v,0)
def last (K : ℕ) (v : V) : V × Fin (K+1) := (v,Fin.last K)

theorem project {x y : V × Fin (K+1)} {w m} (p : Trip (chain G K) x y w m) :
    ∃ z, Trip G x.1 y.1 w z ∧ x.2.val+m = (K+1)*z + y.2.val := by
  induction p with
  | nil u => exact ⟨0,.nil _,by simp⟩
  | @cons u v t c w m e _ ih =>
    obtain ⟨z,hz,eq⟩ := ih
    rcases e with ⟨hu,hi,rfl⟩|⟨hu,hi,he⟩
    · exact ⟨z,by rw [hu,zero_add]; exact hz,by omega⟩
    · exact ⟨z+1,.cons he hz,by rw [Nat.mul_add,Nat.mul_one]; omega⟩

theorem internal (u : V) (i : Fin (K+1)) {t c m}
    (p : Trip (chain G K) (u,i) t c m) :
    ∃ l, Trip (chain G K) (first K u) t c l := by
  induction i using Fin.induction generalizing m with
  | zero => exact ⟨m,p⟩
  | succ i ih =>
    have e : chain G K (u,i.castSucc) (u,i.succ) 0 := Or.inl ⟨rfl,rfl,rfl⟩
    exact ih (m:=m+1) (by simpa using Trip.cons e p)

theorem lift (K : ℕ) {x y : V} {w m} (p : Trip G x y w m) :
    ∃ l, Trip (chain G K) (first K x) (last K y) w l := by
  induction p with
  | nil u => exact internal u (Fin.last K) (.nil _)
  | @cons u v t c w m e _ ih =>
    obtain ⟨l,hl⟩ := ih
    have link : chain G K (last K u) (first K v) c := Or.inr ⟨rfl,rfl,e⟩
    exact internal u (Fin.last K) (.cons link hl)

theorem shortest_iff (K : ℕ) {x y : V} {w} :
    Least (chain G K) (first K x) (last K y) w ↔ Least G x y w := by
  constructor
  · rintro ⟨⟨_,p⟩,low⟩
    obtain ⟨z,hz,_⟩ := project p
    refine ⟨⟨z,hz⟩,?_⟩
    intro c m a
    obtain ⟨l,hl⟩ := lift K a
    exact low c l hl
  · rintro ⟨⟨_,p⟩,low⟩
    refine ⟨lift K p,?_⟩
    intro c m a
    obtain ⟨z,hz,_⟩ := project a
    exact low c z hz

theorem unique (K : ℕ) {L} {p : ℕ → V} (h : Rigid G L p) :
    Rigid (chain G K) ((K+1)*L+K) (extend K p) := by
  obtain ⟨edges,c,hc,hu⟩ := h
  have start : extend K p 0 = first K (p 0) := by simp [extend,first]
  have finish : extend K p ((K+1)*L+K) = last K (p L) := at_pos K p L (Fin.last K)
  refine ⟨?_,c,by rw [start,finish,shortest_iff]; exact hc,?_⟩
  · intro i hi
    let t : Fin (K+1) := ⟨i%(K+1),Nat.mod_lt _ (by omega)⟩
    let z := i/(K+1)
    have de : i = (K+1)*z+t.val := (Nat.div_add_mod i (K+1)).symm
    by_cases ht : t.val = K
    · have hz : z < L := by
        by_contra! hn
        have := Nat.mul_le_mul_left (K+1) hn
        omega
      obtain ⟨w,e⟩ := edges z hz
      have de' : i+1 = (K+1)*(z+1)+(0:Fin (K+1)).val := by
        rw [Nat.mul_add,Nat.mul_one,Fin.val_zero]; omega
      rw [de',at_pos,de,at_pos]
      exact ⟨w,.inr ⟨ht,rfl,e⟩⟩
    · let t' : Fin (K+1) := ⟨t.val+1,by omega⟩
      have de' : i+1 = (K+1)*z+t'.val := by change i+1 = _+(t.val+1); omega
      rw [de',at_pos,de,at_pos]
      exact ⟨0,.inl ⟨rfl,rfl,rfl⟩⟩
  intro u i j c₁ c₂ a b eq
  rw [start] at a
  rw [finish] at b
  obtain ⟨x,hx,ex⟩ := project a
  obtain ⟨y,hy,ey⟩ := project b
  obtain ⟨len,et⟩ := hu u.1 x y c₁ c₂ hx hy eq
  change 0+i = (K+1)*x + u.2.val at ex
  change u.2.val+j = (K+1)*y + K at ey
  constructor
  · rw [←len,Nat.mul_add]; omega
  · rw [zero_add] at ex
    rw [ex,at_pos,←et]


theorem chain_zero (h : ZeroNet G) : ZeroNet (chain G K) := by
  rintro x y c (⟨_,_,e⟩|⟨_,_,e⟩)
  · exact e
  exact h e

theorem chain_nn (h : Nonneg G) : Nonneg (chain G K) := by
  rintro x y c (⟨_,_,e⟩|⟨_,_,e⟩)
  · exact e.ge
  exact h e

theorem chain_up {t : V → ℕ} (h : Increases G t) :
    Increases (chain G K) (fun x => (K+1)*t x.1 + x.2.val) := by
  rintro x y c (⟨e,f,_⟩|⟨a,b,e⟩)
  all_goals dsimp only
  · rw [e,f];omega
  rw [a,b,h e,Nat.mul_add,Nat.mul_one]; omega

end BH.Source
