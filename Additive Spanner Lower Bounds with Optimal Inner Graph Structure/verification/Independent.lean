import OptimalInner
import Lean.Util.FoldConsts

/- Audit harness only. No declaration here is imported by the project.
Reconstruct finite distance and both target statements independently.
The exact checks accept only definitional equality with the given type. -/
namespace Review11
open OptimalInner Obstacle Pipe

def Reach {V : Type} (G : Graph V) (x y : V) (n : ℕ) :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ j < n, G.adj (f j) (f (j+1))

def Minimum {V : Type} (G : Graph V) (x y : V) (n : ℕ) :=
  Reach G x y n ∧ ∀ k, Reach G x y k → n ≤ k

noncomputable def unordered {V : Type} [DecidableEq V] (H : Graph V) := by
  classical
  exact ((H.nodes ×ˢ H.nodes).filter (fun z => H.adj z.1 z.2)).image
    (fun z => ({z.1,z.2} : Finset V))

example : ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ,
    ∃ (m ν : ℕ) (G : Graph (Point (Base m ν))), M < G.nodes.card ∧
    ∀ H : Graph (Point (Base m ν)), ((unordered H).card:ℝ) ≤ C*G.nodes.card →
    ∀ δ : ℝ, (H.nodes = G.nodes ∧ (∀ u v, H.adj u v → G.adj u v) ∧
       ∀ x ∈ G.nodes, ∀ y ∈ G.nodes, ∀ n, Minimum G x y n →
       ∃ l, Minimum H x y l ∧ (l:ℝ) ≤ n+δ) →
    0 < δ ∧ (G.nodes.card:ℝ)^3 < K*δ^17 :=
  theorem_1_3_finite

example : ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ,
    ∃ G : Graph (Point Clique.End), M < G.nodes.card ∧
    ∀ (F : Type) [DecidableEq F] [Fintype F] (H : Weighted (Point Clique.End) F),
    (Fintype.card F : ℝ) ≤ C*G.nodes.card →
    ∀ δ : ℝ, ((∀ e, H.left e ∈ G.nodes ∧ H.right e ∈ G.nodes) ∧
      ∀ x ∈ G.nodes, ∀ y ∈ G.nodes,
        (∀ w s, H.Route x y w s → ∃ n, Minimum G x y n ∧ (n:ℝ) ≤ w) ∧
        ∀ n, Minimum G x y n → ∃ w s, H.Route x y w s ∧ w ≤ (n:ℝ)+δ) →
    0 < δ ∧ (G.nodes.card:ℝ) < K*δ^14 :=
  theorem_1_5_finite

open Outer Stripe Product
section
variable {m ν f d ψ : ℕ} {a r c h : ℤ}

-- Expand the time domains and the unordered supports of every other label.
example (A : Assignment m ν c h) (g : Good m ν f d ψ a r c h) (p : Label)
    (hp : p ∈ family a r (labels c h)) (i : ℕ) (lo : 0 < i) (hi : i < steps a r p) :
    ∃ S : Finset (Finset (Point (Base m ν))), S.card = f ∧ S ⊆ unordered (graph A g) ∧
      S ⊆ (Finset.Ico (Attach.length m ν f d)
        ((Attach.length m ν f d + ψ)*steps a r p)).image
          (fun t => ({liftAt A g p t,liftAt A g p (t+1)} : Finset (Point (Base m ν)))) ∧
      (∀ j : Fin f, let t := (Attach.length m ν f d + ψ)*i+(Attach.D m ν d+j.val);
                    ({liftAt A g p t,liftAt A g p (t+1)} : Finset (Point (Base m ν))) ∈ S) ∧
      ∀ q ∈ family a r (labels c h), p ≠ q → Disjoint S
        ((Finset.Ico (Attach.length m ν f d) ((Attach.length m ν f d + ψ)*steps a r q)).image
          (fun t => ({liftAt A g q t,liftAt A g q (t+1)} : Finset (Point (Base m ν))))) :=
  theorem_6_9_2 A g hp lo hi
end
-- Expand the paper's two sets without using the project's abbreviations.
example (r : ℕ) (hr : 6 ≤ r) :
    let P := (fun xy : ℤ × ℤ =>
      ((xy.1 : ℝ), (xy.2 : ℝ), (xy.1 : ℝ)^2 + (xy.2 : ℝ)^2)) ''
        (Set.Icc (1 : ℤ) (r : ℤ) ×ˢ Set.Icc (1 : ℤ) (r : ℤ))
    let S := {p : ℤ × ℤ × ℤ |
      ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ convexHull ℝ P}
    P.ncard = r^2 ∧ S.Finite ∧ r^4 ≤ 64*S.ncard ∧ S.ncard ≤ 2*r^4 :=
  OptimalInner.Table5.table5 r hr

end Review11

/- Visit raw kernel type and body dependency edges without relying on
Lean.collectAxioms or precomputed axiom extensions. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let imports := env.allImportedModuleNames
  let mut roots : NameSet := {}
  let mut projectMods : NameSet := {}
  let mut todo : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some mod := imports[idx.toNat]? then
        if (`OptimalInner).isPrefixOf mod then
          roots := roots.insert name
          projectMods := projectMods.insert mod
          todo := todo.push name
  let initial := todo.size
  let mut seen := roots
  let mut ax : NameSet := {}
  let mut links : Nat := 0
  for i in [:1000000] do
    if i >= todo.size then break
    let name := todo[i]!
    let some ci := kernel.find? name | throwError "Missing kernel declaration {name}"
    if let .axiomInfo _ := ci then
      if roots.contains name then throwError "Project axiom {name}"
      unless #[`propext,`Classical.choice,`Quot.sound].contains name do
        throwError "Unexpected dependency {name}"
      ax := ax.insert name
    if roots.contains name then
      if let .opaqueInfo _ := ci then throwError "Project opaque {name}"
    let mut localNames : Array String := #[]
    for child in ci.getUsedConstantsAsSet.toList do
      links := links+1
      if roots.contains name && roots.contains child then
        localNames := localNames.push child.toString
      unless seen.contains child do
        seen := seen.insert child
        todo := todo.push child
    if roots.contains name then
      logInfo m!"NODE|{name}|{String.intercalate "|" localNames.toList}"
  if todo.size >= 1000000 then throwError "Traversal exceeded cap"
  unless initial == 1740 && projectMods.toList.length == 45 do
    throwError "Wrong root set {initial} / {projectMods.toList.length}"
  logInfo m!"RAW|{initial}|{projectMods.toList.length}|{todo.size}|{links}|{ax.toList}"
