import LovaszWoodall.ReductionClosed

/-! Public statements in the notation of the manuscript, with k explicit. -/
namespace LW.Paper
variable {n k : Nat} {G : Graph n} {M : Matching n}

/-- Corollary 1.4, obtained without the two-cycle theorem. -/
theorem lovasz_woodall (positive : 1 ≤ k) (conn : KConnected G k)
    (mat : IsMatching G M) (size : M.length = k)
    (parity : k % 2 = 0 ∨ Connected (Minus G M)) :
    ∃ C, Cycle G.adj C ∧ ∀ f ∈ M, C.e f := by
  subst k
  exact direct_verified (G:=G) (M:=M) ⟨positive,conn,mat,parity⟩

/-- Theorem 1.2, including k = 1 and k = 2. -/
theorem kawarabayashi (positive : 1 ≤ k) (conn : KConnected G k)
    (mat : IsMatching G M) (size : M.length = k)
    (parity : k % 2 = 0 ∨ Connected (Minus G M)) :
    (∃ C, Cycle G.adj C ∧ ∀ f ∈ M, C.e f) ∨
    (∃ C D, Cycle G.adj C ∧ Cycle G.adj D ∧ Apart C.v D.v ∧
      ∀ f ∈ M, C.e f ∨ D.e f) :=
  Or.inl (lovasz_woodall positive conn mat size parity)

/-- Theorem 1.3. -/
theorem main (lower : 3 ≤ k) (conn : KConnected G k)
    (mat : IsMatching G M) (size : M.length = k)
    (half : ∃ C, Cycle G.adj C ∧ Good M C ∧ k ≤ 2 * score C M)
    (parity : k % 2 = 0 ∨ Connected (Minus G M)) :
    ∃ C, Cycle G.adj C ∧ ∀ f ∈ M, C.e f := by
  subst k
  exact main_verified (G:=G) (M:=M) ⟨by omega,conn,mat,parity⟩ lower half
end LW.Paper
