import LovaszWoodall.Live
namespace LW.Multi
open Block Classical
variable {n : Nat} {A B U W : Region n} {x y : V n}
def both (A B : Region n) := fun i => A i ∧ B i
noncomputable def cost (A U : Region n) := card (both A U)
noncomputable def tally (A : Region n) (L : List (Region n)) := (L.map (cost A)).sum
theorem small (h : ∀ i, A i → i=x ∨ i=y) : card A ≤ 2 :=
  length_le (R:=[x,y]) (nd _) (fun i m => by simpa using h i (mem.mp m))
theorem tiny (h : ∀ i, A i → i=x) : card A ≤ 1 :=
  length_le (R:=[x]) (nd _) (fun i m => by simpa using h i (mem.mp m))
theorem empty (h : ∀ i, ¬ A i) : card A = 0 :=
  card_perm (L:=[]) (by simp) (fun i => by simp [h i])
theorem at_least (m : A x) : 1 ≤ card A :=
  length_le (L:=[x]) (R:=enum A) (by simp) (by simpa using mem.mpr m)
theorem positive (m : 1 ≤ card A) : ∃ x, A x := by
  apply byContradiction
  intro no
  have := empty (A:=A) (fun i k => no ⟨_,k⟩)
  omega
theorem two (m : 2 ≤ card A) : ∃ x y, x ≠ y ∧ A x ∧ A y := by
  obtain ⟨x,l⟩ := positive (A:=A) (by omega)
  apply byContradiction
  intro no
  have := tiny (A:=A) (x:=x) (fun i k => byContradiction (fun e => no ⟨_,_,e,k,l⟩))
  omega
theorem tally_le (L : List (Region n)) (sub : ∀ i, A i → ∃ U ∈ L, U i) : card A ≤ tally A L := by
  let K := L.flatMap (fun U => enum (both A U))
  have c : card A ≤ K.length := by
    apply length_le (nd _)
    intro i m
    obtain ⟨U,h,v⟩ := sub i (mem.mp m)
    exact List.mem_flatMap.mpr ⟨U,h,mem.mpr ⟨mem.mp m,v⟩⟩
  simpa [K,List.length_flatMap,Function.comp_def,card,tally,cost] using c

theorem cap (L : List (Region n)) (b : Nat) (h : ∀ U ∈ L, cost A U + cost B U ≤ b) :
    tally A L + tally B L ≤ b*L.length ∧ (b*L.length ≤ tally A L + tally B L →
      ∀ U ∈ L, cost A U + cost B U = b) := by
  induction L with
  | nil => simp [tally]
  | cons t L ih =>
    have p := h t (by simp)
    obtain ⟨k,e⟩ := ih (fun U m => h U (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,Nat.mul_succ,tally,List.map_cons,List.sum_cons] at *
    refine ⟨by omega,?_⟩
    intro l U m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact e (by omega) U m

theorem single_cap (L : List (Region n)) (h : ∀ U ∈ L, cost A U ≤ 1) : tally A L ≤ L.length := by
  induction L with
  | nil => simp [tally]
  | cons t L ih =>
    have p := h t (by simp)
    have k := ih (fun U m => h U (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,tally,List.map_cons,List.sum_cons] at *
    omega
end LW.Multi
