import LovaszWoodall.Arms
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n}

/-- Equality of a sum with its uniform lower bound forces pointwise equality. -/
theorem uniform {α : Type} (L : List α) (F : α → Nat) (b : Nat)
    (lo : ∀ x ∈ L, b ≤ F x) :
    L.length*b ≤ (L.map F).sum ∧
      ((L.map F).sum ≤ L.length*b → ∀ x ∈ L, F x = b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h,e⟩ := ih (fun x t => lo x (List.mem_cons_of_mem _ t))
    have ha := lo a (by simp)
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq x hx
    rcases List.mem_cons.mp hx with rfl|t
    · omega
    · exact e (by omega) _ t

/-- 4.5. Each nonneighbor is charged to the degree deficit, including
    the vertex itself. Boundary inequalities force a clique. -/
theorem clique45 (G : Graph n) (L : List (V n)) (F : V n → Nat) (q d : Nat)
    (hr : 2 ≤ L.length) (rd : L.length ≤ d) (dq : d ≤ q)
    (boundary : ∀ x ∈ L, ∀ B : List (V n), B.Nodup →
      (∀ y ∈ B, y ∈ L ∧ ¬ G.adj x y) → q+1+B.length ≤ F x + L.length)
    (marks : (L.map F).sum ≤ 2*d+L.length*(q-d)) :
    (∀ x ∈ L, F x = q+2-L.length) ∧
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.adj x y) ∧ (L.length = 2 ∨ d = L.length) := by
  have lo : ∀ x ∈ L, q+2-L.length ≤ F x := by
    intro x hx
    have h := boundary x hx [x] (by simp) (by simpa using And.intro hx (G.ir x))
    simp only [List.length_cons,List.length_nil] at h
    omega
  obtain ⟨lower,eq⟩ := uniform L F _ lo
  obtain ⟨total,alt⟩ := block_count hr rd dq lower marks
  have tight := eq (Nat.le_of_eq total)
  refine ⟨tight,?_,alt⟩
  intro x hx y hy ne
  apply Classical.byContradiction
  intro no
  have h := boundary x hx [x,y] (by simp [ne]) (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,G.ir _⟩
    · exact ⟨hy,no⟩)
  simp only [List.length_cons,List.length_nil] at h
  have := tight x hx
  omega

def Omits (G : Graph n) (M : Matching n) (f : Edge n) (C : Trace n) :=
  Cycle G.adj C ∧ Good M C ∧ ¬ C.e f ∧ ∀ g ∈ M, ¬ C.e g → g = f

def FixedMin (G : Graph n) (M : Matching n) (f : Edge n) (C : Trace n) :=
  ∀ D, Omits G M f D → C.size ≤ D.size

theorem fixed_min (h : Omits G M f C) (b : Best G M C) :
    ∃ D, Omits G M f D ∧ Best G M D ∧ FixedMin G M f D := by
  obtain ⟨D,⟨o,l⟩,m⟩ := attain (fun T => Omits G M f T ∧ T.size ≤ C.size)
    (fun T => C.size-T.size) C.size (fun _ _ => Nat.sub_le _ _) ⟨C,h,Nat.le_refl _⟩
  have same : ∀ g ∈ M, C.e g ↔ D.e g := by
    intro g mem
    constructor
    · intro hc
      apply Classical.byContradiction
      intro hd
      exact h.2.2.1 ((o.2.2.2 g mem hd) ▸ hc)
    · intro hd
      apply Classical.byContradiction
      intro hc
      exact o.2.2.1 ((h.2.2.2 g mem hc) ▸ hd)
  have scores : ∀ L : Matching n, (∀ g ∈ L, C.e g ↔ D.e g) → score C L = score D L := by
    intro L
    induction L with
    | nil => intro; rfl
    | cons g L ih =>
      intro hs
      obtain ht := hs g (by simp)
      by_cases yes : C.e g <;> simp [score,← ht,yes,ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))]
  have eq := scores M same
  refine ⟨D,o,⟨o.1,o.2.1,by rw [← eq]; exact b.2.2.1,?_⟩,?_⟩
  · rw [← eq]; exact b.2.2.2
  · intro E he
    by_cases le : E.size ≤ C.size
    · have := m E ⟨he,le⟩
      omega
    omega

def ShortComparison46 : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → f ∈ M →
    Omits G M f C → FixedMin G M f C → Segments G M C f →
    Shared G f → Nonempty (Ring G M) ∨ MarkWitness G M (score C M)

theorem bridge_v4 (s : Structure45) (comp : ShortComparison46) : BridgeProfile := by
  intro n G M C f h k mx b m miss uniq
  obtain ⟨D,o,t,l⟩ := fixed_min (f := f) ⟨b.1,b.2.1,miss,uniq⟩ b
  have seg := s h k mx t m o.2.2.1 o.2.2.2
  have half := t.2.2.1
  have no := no_common_of_witness mx.1 (by omega : 2 ≤ score D M)
    (comp h k mx t m o l seg)
  exact corollary47 (s h k mx b m miss uniq) no

theorem small_v4 (h : Hyp G M) (k : M.length ≤ 2) : Goal G M := by
  have := h.pos
  by_cases e : M.length = 1
  · exact one_case h e
  exact two_case_closed h (by omega)

theorem thm13_conditional (red : RemainingReduction) (s : Structure45)
    (comp : ShortComparison46) (arcs : ArcConstruction) : Thm13 := by
  have bp : BridgeProfile := bridge_v4 s comp
  intro n₀ G₀ M₀ h₀
  refine theorem13_of_steps ?_ bp (derive_exchange bp arcs) h₀
  intro n G M C h k mx b
  exact red h k mx b (ready b)

theorem conditional_v4 (kawa : Kawarabayashi) (red : RemainingReduction)
    (s : Structure45) (comp : ShortComparison46) (arcs : ArcConstruction) : LovaszWoodall :=
  conjecture_of_theorem13 two_case_closed kawa (thm13_conditional red s comp arcs)

#check conditional_v4
#print axioms two_case_closed
#print axioms path_through_edge
#print axioms small_v4
#print axioms Hop.hopping_v4_of_geometry
#print axioms clique45
#print axioms fixed_min
#print axioms bridge_v4
#print axioms thm13_conditional
#print axioms conditional_v4
end LW
