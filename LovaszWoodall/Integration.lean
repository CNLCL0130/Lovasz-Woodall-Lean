import LovaszWoodall.Borders
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n}

/-- Data on the two classes and the intervening pair of consecutive segments. -/
def MultiGeometry : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n}, Hyp G M →
    3 ≤ M.length → Maximal G M → Best G M C → HopReady G M C →
    score C M + 2 ≤ M.length → Nonempty (Layout44 G M C)

/-- This part is only needed after the common-neighbor obstruction is excluded. -/
def BorderGeometry : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → f ∈ M →
    Omits G M f C → ¬ Shared G f → Nonempty (Borders45 G M C f)

/-- Geometry of the common path and retained marks, before forming any ring. -/
def ComparisonGeometry : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → f ∈ M →
    Omits G M f C → FixedMin G M f C → Shared G f →
    Nonempty (ComparisonData G M (score C M))

theorem reduction_of_layout (multi : MultiGeometry) : RemainingReduction := by
  intro n G M C h k mx b ready'
  have lt := count_le C M
  have nf : score C M ≠ M.length := fun eq => mx.1 ⟨_,b.1,full_iff.mp eq⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨L⟩ := multi h k mx b ready' (by omega)
  exact no_layout44 h mx b L

theorem comparison_of_paths (data : ComparisonGeometry) : ShortComparison46 := by
  intro n G M C f h k mx b m o l _ sh
  obtain ⟨D⟩ := data h k mx b m o l sh
  exact .inr (comparison_witness D)

theorem no_shared_of_paths (data : ComparisonGeometry) (h : Hyp G M) (k : 3 ≤ M.length)
    (mx : Maximal G M) (b : Best G M C) (m : f ∈ M) (o : Omits G M f C) :
    ¬ Shared G f := by
  obtain ⟨D,d,t,l⟩ := fixed_min o b
  have := t.2.2.1
  apply no_common_of_witness (q:=score D M) mx.1 (by omega)
  intro sh
  obtain ⟨w⟩ := data h k mx t m d l sh
  exact .inr (comparison_witness w)

theorem structure_of_borders (data : BorderGeometry) (comp : ComparisonGeometry) :
    Structure45 := by
  intro n G M C f h k mx b m miss uniq
  have o : Omits G M f C := ⟨b.1,b.2.1,miss,uniq⟩
  have no := no_shared_of_paths comp h k mx b m o
  obtain ⟨L⟩ := data h k mx b m o no
  exact L.segments h k mx b m o no

theorem balance_of_borders (data : BorderGeometry) (comp : ComparisonGeometry) :
    EndpointBalance := by
  intro n G M h k mx u _
  have o : Omits G M u.edge u.cyc := ⟨u.best.1,u.best.2.1,u.missed,
    fun i m a => Classical.byContradiction (fun d => a (u.rest _ m d))⟩
  have no := no_shared_of_paths comp h k mx u.best u.inside o
  obtain ⟨L⟩ := data h k mx u.best u.inside o no
  exact border_balance L h mx no

theorem main_geometry (multi : MultiGeometry) (border : BorderGeometry)
    (comp : ComparisonGeometry) : Thm13 :=
  main_partial (reduction_of_layout multi) (structure_of_borders border comp)
    (comparison_of_paths comp) (balance_of_borders border comp)

theorem result_geometry (kawa : Kawarabayashi) (multi : MultiGeometry)
    (border : BorderGeometry) (comp : ComparisonGeometry) : LovaszWoodall :=
  conjecture_of_theorem13 two_case_closed kawa (main_geometry multi border comp)
end LW
