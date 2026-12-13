import LovaszWoodall.Closing
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {u : Choice G M}
  {σ : Edge n → Edge n}

theorem Orient.cover (o : Orient σ) (M : Matching n) :
    Represents (M.map σ) M ∧ Represents M (M.map σ) := by
  constructor
  · intro e me
    refine ⟨σ e,List.mem_map.mpr ⟨_,me,rfl⟩,?_⟩
    rcases o e with h|h
    · rw [h]; exact Or.inl ⟨rfl,rfl⟩
    rw [h]; exact Or.inr ⟨rfl,rfl⟩
  · intro e me
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp me
    refine ⟨f,mf,?_⟩
    rcases o f with h|h
    · rw [h]; exact Or.inl ⟨rfl,rfl⟩
    rw [h]; exact Or.inr ⟨rfl,rfl⟩

theorem Orient.max (o : Orient σ) (mx : Maximal G M) : Maximal G (M.map σ) :=
  ⟨fun h => mx.1 (transfer (o.cover M).1 h),
    fun H sub no => mx.2 H sub (fun h => no (transfer (o.cover M).2 h))⟩

theorem Orient.mixed_eq (o : Orient σ) (fix : σ u.edge = u.edge) :
    (o.choice u fix).mixed = u.mixed := by
  let D : Trace n := {u.cyc with e := fun e => u.cyc.e e ∧
    ((u.pr.col.red e.1 ∧ u.pr.col.blue e.2) ∨ (u.pr.col.blue e.1 ∧ u.pr.col.red e.2))}
  have iff : ∀ e, D.e (σ e) ↔ D.e e := by
    intro e
    unfold D
    simp only [o.edge u.best.1]
    rcases o e with h|h
    · rw [h]
    rw [h]
    simp only [Prod.fst_swap,Prod.snd_swap,and_comm,or_comm]
  have eq : ∀ L, score D (L.map σ) = score D L := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [List.map_cons,score,score,ih]
      by_cases m : D.e e
      · rw [if_pos m,if_pos ((iff _).mpr m)]
      rw [if_neg m,if_neg (fun t => m ((iff _).mp t))]
  exact eq M

def Normal (u : Choice G M) :=
  ∀ f ∈ M, u.cyc.e f → ¬ (u.pr.col.blue f.1 ∧ u.pr.col.red f.2)

theorem normalized (h : Hyp G M) (mx : Maximal G M) (s : Shortest u) :
    ∃ N : Matching n, Represents N M ∧ Hyp G N ∧ Maximal G N ∧ N.length=M.length ∧
    ∃ v : Choice G N, Optimal v ∧ Normal v := by
  classical
  let A := fun w : Σ K : Matching n, Choice G K =>
    Represents w.1 M ∧ Hyp G w.1 ∧ Maximal G w.1 ∧ w.1.length = M.length ∧ Shortest w.2
  have self : Represents M M := fun e me => ⟨e,me,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨⟨K,w⟩,⟨r,b,m,l,t⟩,top⟩ := attain A (fun w => w.2.mixed) M.length
    (fun z hz => Nat.le_trans z.2.bound (Nat.le_of_eq hz.2.2.2.1))
    ⟨⟨M,u⟩,self,h,mx,rfl,s⟩
  let σ : Edge n → Edge n := fun e =>
    if w.cyc.e e ∧ w.pr.col.blue e.1 ∧ w.pr.col.red e.2 then e.swap else e
  have o : Orient σ := by
    intro e; unfold σ; split
    · exact Or.inr rfl
    exact Or.inl rfl
  have fix : σ w.edge = w.edge := by simp [σ,w.missed]
  have rep : Represents (K.map σ) M := by
    intro e me
    obtain ⟨f,mf,of'⟩ := r e me
    refine ⟨σ f,List.mem_map.mpr ⟨_,mf,rfl⟩,?_⟩
    rcases o f with h|h
    · rw [h]; exact of'
    rw [h]; exact flip.mp of'
  have len : (K.map σ).length = M.length := by rw [List.length_map]; exact l
  refine ⟨_,rep,o.hyp b,o.max m,len,o.choice w fix,⟨o.short fix t,?_⟩,?_⟩
  · intro v sv
    rw [o.mixed_eq]
    exact top ⟨_,v⟩ ⟨rep,o.hyp b,o.max m,len,sv⟩
  · intro e me
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp me
    change w.cyc.e (σ f) → ¬ (w.pr.col.blue (σ f).1 ∧ w.pr.col.red (σ f).2)
    rw [o.edge w.best.1]
    intro seen pair
    unfold σ at pair
    split at pair
    · rename_i hk
      exact w.pr.col.apart _ hk.2.2 pair.1
    · rename_i hk; exact hk ⟨seen,pair⟩
end LW
