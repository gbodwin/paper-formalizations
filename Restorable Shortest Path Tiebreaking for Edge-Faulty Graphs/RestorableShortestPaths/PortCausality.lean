import RestorableShortestPaths.PortConclusion

/-! Locality before the successful-tape restriction. The state, network,
and random tape may change outside the view of a single processor. -/
namespace RestorableShortestPaths.Distributed.Truncated
open Local Blocks

namespace PortMarks
variable {n σ q : Nat} {x : Fin n} {P P' : Neighbors n} {A A' : State n}
    {a a' : Shift (addresses₁ n) q}

theorem offer_local (ha : A x = A' x) (hw : privateWord a x = privateWord a' x) (y : Fin n) :
    offer σ A a x y = offer σ A' a' x y := by
  have he : Offers A a x y = Offers A' a' x y := by
    funext s
    simp only [Offers,ha,hw]
  rw [offer,offer,he]

theorem ports_eq {xs : List (Fin n)} {r r' : Fin n → PacketList}
    (h : ∀ y ∈ xs, r y = r' y) :
    (fun y => readPort xs y r) = fun y => readPort xs y r' := by
  funext y
  by_cases hy : y ∈ xs
  · simp [readPort,hy,h y hy]
  · simp [readPort,hy]

theorem initial_local (hp : P x=P' x) (ha : A x=A' x)
    (hw : privateWord a x = privateWord a' x)
    (hin : ∀ y ∈ P x, offer σ A a y x = offer σ A' a' y x) :
    run P σ A a 0 x = run P' σ A' a' 0 x := by
  have he := ports_eq (r:=fun y => offer σ A a y x) (r':=fun y => offer σ A' a' y x) hin
  funext s
  simp only [run,first,← hp,ha,hw,show ∀ y, readPort (P x) y (fun z => offer σ A a z x) =
    readPort (P x) y (fun z => offer σ A' a' z x) from congrFun he]

theorem advance_local (hp : P x=P' x) (ha : A x=A' x) (j : Nat)
    (hin : ∀ y ∈ P x, packets σ (run P σ A a j y) = packets σ (run P' σ A' a' j y)) :
    run P σ A a (j+1) x = run P' σ A' a' (j+1) x := by
  let r := fun y => packets σ (run P σ A a j y)
  let r' := fun y => packets σ (run P' σ A' a' j y)
  have he (y : Fin n) : readPort (P x) y r = readPort (P x) y r' :=
    congrFun (ports_eq (r:=r) (r':=r') hin) y
  funext s
  dsimp [r,r'] at he
  simp only [run,advance,← hp,ha,he]

end PortMarks

namespace PortRelay

variable {n σ H B : Nat} {x : Fin n} {P P' : Neighbors n} {R R' : Tables n}
  {A A' : State n} {U U' : Memory n (addresses₁ n)}

def outgoing (P : Neighbors n) (R : Tables n) (U : Memory n (addresses₁ n))
    (H B σ j : Nat) (x : Fin n) :=
  tagArc (capacity₁ σ H B) (sparseAt R H B x (send P R U H B σ j x))

theorem site_eq {raw raw' : Mail n} (h : raw x=raw' x) (bits σ H : Nat) (s : Fin n) :
    baseFrom bits σ H raw s x = baseFrom bits σ H raw' s x := by
  funext k
  simp only [baseFrom,h]

theorem outgoing_local (hp : P x=P' x) (hu : ∀ i, U i x=U' i x)
    (hx : ∀ s, R s x=R' s x) (hr : ∀ y ∈ P x, ∀ s, R s y=R' s y)
    (j : Nat) (hin : ∀ y ∈ P x, ∀ k, k<j →
      outgoing P R U H B σ k y = outgoing P' R' U' H B σ k y) :
    send P R U H B σ j x = send P' R' U' H B σ j x := by
  funext s e
  have hpar : parent R U H B s e x = parent R' U' H B s e x := by
    simp only [parent,active,offset,allNear,query,hx,hu]
    rfl
  have hf : fallback R H s x = fallback R' H s x := by simp only [fallback,old,hx]
  cases j with
  | zero =>
    rw [send,send,hpar,hf]
  | succ k =>
    rw [send,send,hpar,hf,← hp]
    cases parent R' U' H B s e x with
    | none => rfl
    | some y =>
      by_cases hy : y ∈ P x
      · change (if y ∈ P x then receive R H B k s e y (outgoing P R U H B σ k y) else none) =
          (if y ∈ P x then receive R' H B k s e y (outgoing P' R' U' H B σ k y) else none)
        simp only [hy,ite_true,hin y hy k (by omega),receive,active,offset,allNear,query,
          fallback,old,hr y hy]
        rfl
      · simp [hy]

theorem batch_local (hp : P x=P' x) (hu : ∀ i, U i x=U' i x)
    (hx : ∀ s, R s x=R' s x) (hr : ∀ y ∈ P x, ∀ s, R s y=R' s y)
    (j : Nat) (hin : ∀ y ∈ P x, ∀ k, k<j →
      outgoing P R U H B σ k y = outgoing P' R' U' H B σ k y) :
    outgoing P R U H B σ j x = outgoing P' R' U' H B σ j x := by
  unfold outgoing
  rw [outgoing_local hp hu hx hr j hin]
  apply congrArg
  funext i
  simp only [sparseAt,active,offset,allNear,query,hx]
  rfl

theorem row_local (hp : P x=P' x) (ha : A x=A' x) (hu : ∀ i, U i x=U' i x)
    (hx : ∀ s, R s x=R' s x) (hr : ∀ y ∈ P x, ∀ s, R s y=R' s y)
    (hin : ∀ y ∈ P x, ∀ k, k<H →
      outgoing P R U H B σ k y = outgoing P' R' U' H B σ k y) :
    oneRow P R A U H B σ x = oneRow P' R' A' U' H B σ x := by
  funext s e
  have eq : collect P R U H B σ x s e = collect P' R' U' H B σ x s e := by
    apply congrArg List.reverse
    apply List.filterMap_congr
    intro j hj
    have he := outgoing_local (σ:=σ) (H:=H) (B:=B) hp hu hx hr j
      (fun y hy k hk => hin y hy k (hk.trans (List.mem_range.mp hj)))
    exact congrFun (congrFun he s) e
  simp only [oneRow,old,eq,publish,allNear,query,hx,hu,row,ha]
  rfl

end PortRelay
end RestorableShortestPaths.Distributed.Truncated
