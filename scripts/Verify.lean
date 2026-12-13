import LovaszWoodall.Paper
import Lean
open LW Lean Elab Command

-- Exact types. Every right-hand side must work without an additional proof argument.
example : LW.RemainingReduction := @LW.remaining_verified
example : LW.Structure45 := @LW.structure_verified
example : LW.ShortComparison46 := @LW.short_verified
example : LW.EndpointBalance := @LW.endpoint_verified
example : LW.Kawarabayashi := @LW.kawarabayashi_verified
example : LW.Thm13 := @LW.main_verified
example : LW.LovaszWoodall := @LW.direct_verified
example : LW.LovaszWoodall := @LW.result_verified

-- A direct test of the corollary, spelling out the hypotheses and conclusion.
example {n k : Nat} {G : LW.Graph n} {M : List (LW.Edge n)}
    (pos : 1 ≤ k) (bound : k < n)
    (connected : ∀ X : List (Fin n), X.length < k → ∀ x y, x ∉ X → y ∉ X →
      ∃ P, LW.Path G.adj x y P ∧ ∀ z, P.v z → z ∉ X)
    (edges : ∀ f ∈ M, G.adj f.1 f.2)
    (matching : M.Pairwise (fun e f =>
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2))
    (size : M.length = k)
    (parity : k % 2 = 0 ∨ ∀ x y, ∃ P,
      LW.Path (fun a b => G.adj a b ∧ ∀ f ∈ M, ¬ LW.Same f a b) x y P) :
    ∃ a b P, LW.Path G.adj a b P ∧ G.adj b a ∧ 3 ≤ P.size ∧
      ∀ f ∈ M, P.e f ∨ LW.Same f a b := by
  obtain ⟨_,⟨a,b,P,p,e,s,rfl⟩,t⟩ :=
    LW.Paper.lovasz_woodall (G:=G) (M:=M) pos ⟨bound,connected⟩ ⟨edges,matching⟩ size parity
  exact ⟨_,_,_,p,e,s,t⟩

#print LW.Hyp
#print LW.Thm13
#print LW.LovaszWoodall
#check @LW.Paper.main
#check @LW.Paper.lovasz_woodall
#check @LW.Paper.kawarabayashi
#check @LW.HopOne.Arena.separation
#check @LW.HopOne.Arena.second
#check @LW.positive_reduction
#check @LW.switch48
#print axioms LW.main_verified
#print axioms LW.direct_verified
#print axioms LW.result_verified

run_cmd do
  for name in [``LW.small_v4, ``LW.Fan.saturation,
      ``LW.HopOne.Arena.separation, ``LW.HopOne.Arena.second,
      ``LW.Multi.Net.lift_channels, ``LW.Multi.first_best,
      ``LW.Multi.Context.multipartite, ``LW.Multi.Context.Fixed.bipartite,
      ``LW.Multi.Context.Picture.opposite, ``LW.Multi.Context.Duel.layout,
      ``LW.positive_reduction, ``LW.remaining_verified, ``LW.structure_verified,
      ``LW.short_verified, ``LW.endpoint_verified, ``LW.bridge_verified,
      ``LW.switch48, ``LW.local49, ``LW.main_verified, ``LW.maximal_half,
      ``LW.direct_verified, ``LW.kawarabayashi_verified, ``LW.result_verified,
      ``LW.Paper.main, ``LW.Paper.kawarabayashi, ``LW.Paper.lovasz_woodall] do
    let ax ← Lean.collectAxioms name
    for a in ax do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {name}"
    logInfo m!"PASS {name} {ax}"
  logInfo "All exact types and axiom checks passed."
