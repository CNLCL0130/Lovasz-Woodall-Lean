import LovaszWoodall.Arc44
namespace LW
open Classical Multi
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n}
theorem Multi.Context.impossible {F : Context n} (t : F.Top C) : False := by
  obtain ⟨P,u,lo⟩ := min_nat F.Top (fun D => card ((F.net D).fringe F.Z)) ⟨_,t⟩
  have k : F.Fixed P := ⟨u,lo⟩
  obtain ⟨_,d⟩ := k.duel
  obtain ⟨w⟩ := d.layout
  exact no_layout_positive F.h F.mx u.cy u.good u.best w

/-- The reduction requires only one matching edge on an optimal good cycle. -/
theorem positive_reduction (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (cy : Cycle G.adj C) (good : Good M C) (used : ∃ e ∈ M, C.e e)
    (opt : ∀ D, Cycle G.adj D → Good M D → score D M ≤ score C M) :
    score C M + 1 = M.length := by
  have ex : ∃ e ∈ M, ¬ C.e e := by
    apply byContradiction
    intro no
    exact mx.1 ⟨_,cy,fun e m => byContradiction (fun v => no ⟨_,m,v⟩)⟩
  obtain ⟨e,m,v⟩ := ex
  have pos := List.length_pos_of_mem (mem_missed.mpr ⟨m,v⟩)
  have eq := (partition M C).2
  by_cases many : 2 ≤ (missed M C).length
  · let F : Context n := ⟨G,M,missed M C,h,mx,k,many,filter_mat h.mat _⟩
    exact (Context.impossible (F:=F) (C:=C) ⟨cy,good,rfl,used,opt⟩).elim
  omega

theorem remaining_verified : RemainingReduction := by
  intro n G M C h k mx b _
  apply positive_reduction h k mx b.1 b.2.1 _ b.2.2.2
  have := b.2.2.1
  have := (partition M C).1
  obtain ⟨e,t⟩ := List.exists_mem_of_length_pos (show 0 < (seen M C).length by omega)
  exact ⟨_,mem_seen.mp t⟩

theorem main_verified : Thm13 := main_after_short remaining_verified

theorem maximal_half (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M) : Half G M := by
  obtain ⟨C,cy,good,u,opt⟩ := first_best h (by omega)
  have := positive_reduction h k mx cy good u opt
  exact ⟨_,cy,good,by omega⟩

/-- Independent of the two-cycle theorem. -/
theorem direct_verified : LovaszWoodall := by
  have s : SparseStart := by
    intro n G M h k mx _ _ _
    exact maximal_half h k mx
  intro n G M h
  exact reduce_start s main_verified h

theorem kawarabayashi_verified : Kawarabayashi := by
  intro n G M h _
  exact Or.inl (direct_verified h)

theorem result_verified : LovaszWoodall :=
  result_after_short kawarabayashi_verified remaining_verified

#print axioms remaining_verified
#print axioms main_verified
#print axioms direct_verified
#print axioms kawarabayashi_verified
#print axioms result_verified
end LW
