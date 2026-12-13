import LovaszWoodall.Area
namespace LW.Block
variable {n : Nat} {G : Graph n} {M : Matching n} {f g : Edge n} {x a : V n}
theorem used_mem : x ∈ usedEnds f M ↔ ∃ i ∈ M, i ≠ f ∧ EndOf i x := by
  simp only [usedEnds,List.mem_flatMap]
  apply exists_congr
  intro i
  by_cases h : i=f <;> simp [h,EndOf]

theorem used_nd (m : IsMatching G M) (f : Edge n) : (usedEnds f M).Nodup := by
  induction M with
  | nil => simp [usedEnds]
  | cons e L ih =>
    obtain ⟨dis,d⟩ := List.pairwise_cons.mp m.2
    have t := ih ⟨fun _ h => m.1 _ (List.mem_cons_of_mem _ h),d⟩
    have eq : usedEnds f (e::L) = (if e=f then [] else [e.1,e.2]) ++ usedEnds f L := rfl
    rw [eq]
    split
    · exact t
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons]
    have ne : e.1 ≠ e.2 := by
      have adj := m.1 e (by simp)
      intro eq; rw [eq] at adj; exact G.ir _ adj
    refine ⟨fun h => ?_,?_,t⟩
    · obtain ⟨i,mi,_,o⟩ := used_mem.mp (h.resolve_left ne)
      exact o.elim (dis i mi).1 (dis i mi).2.1
    intro h
    obtain ⟨i,mi,_,o⟩ := used_mem.mp h
    exact o.elim (dis i mi).2.2.1 (dis i mi).2.2.2

theorem used_len (d : M.Nodup) (mf : f ∈ M) :
    (usedEnds f M).length + 2 = 2*M.length := by
  have none : ∀ L : Matching n, f ∉ L → (usedEnds f L).length=2*L.length := by
    intro L
    induction L with
    | nil => simp [usedEnds]
    | cons e L ih =>
      intro h
      simp at h
      have z := ih h.2
      have eq : usedEnds f (e::L) = (if e=f then [] else [e.1,e.2]) ++ usedEnds f L := rfl
      rw [eq,if_neg (Ne.symm h.1)]
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
  induction M with
  | nil => simp at mf
  | cons e L ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have eq : usedEnds f (e::L) = (if e=f then [] else [e.1,e.2]) ++ usedEnds f L := rfl
    rw [eq]
    by_cases t : e=f
    · subst e; simp [none L n]; omega
    have := ih d ((List.mem_cons.mp mf).resolve_left (Ne.symm t))
    rw [if_neg t]; simp only [List.length_append,List.length_cons,List.length_nil]; omega

namespace Scene
variable {S : Scene n}

theorem terminals (m : x ∈ usedEnds S.f S.M) :
    S.C.v x ∧ ∀ a, ¬ S.area a x := by
  obtain ⟨i,mi,ne,o⟩ := used_mem.mp m
  have hit : S.C.e i := Classical.byContradiction (fun no => ne (S.o.2.2.2 _ mi no))
  have p := S.o.1.inc hit
  rcases o with rfl|rfl
  · exact ⟨p.1,fun _ => (away mi).1⟩
  exact ⟨p.2,fun _ => (away mi).2⟩

theorem unused (S : Scene n) (L : List (V n)) (small : L.length < S.M.length) :
    ∃ x, S.C.v x ∧ (∀ a, ¬ S.area a x) ∧ x ∉ L := by
  apply Classical.byContradiction
  intro no
  have len := used_len (matching_nd S.h.mat) S.mf
  have le := length_le (used_nd S.h.mat S.f) (R:=L) (by
    intro i m
    obtain ⟨v,t⟩ := terminals (S:=S) m
    exact Classical.byContradiction (fun h => no ⟨_,v,t,h⟩))
  have := S.k
  omega

theorem separator (S : Scene n) (L : List (V n)) (Y : Region n) (start : Y x)
    (nx : x ∉ L) (inside : ∀ v, Y v → S.D v ∨ ∃ i, S.area i v)
    (closed : ∀ v w, Y v → S.G.adj v w → w ∉ L → Y w) : S.M.length ≤ L.length := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨i,vi,off,free⟩ := S.unused L lt
  exact Nat.not_le_of_gt lt (frontier_bound S.h.conn
    ⟨Y,x,i,L,Nat.le_refl _,start,fun m => (inside i m).elim (fun d => S.core.1.off i d vi)
      (fun e => by obtain ⟨a,h⟩ := e; exact off a h),nx,free,closed⟩)

theorem bound (da : S.D a) (B : List (V n)) (ndB : B.Nodup)
    (sub : ∀ y ∈ B, y ∈ enum S.D ∧ ¬ S.G.adj a y) :
    score S.C S.M + 1 + B.length ≤ (enum (S.rim a)).length + (enum S.D).length := by
  obtain ⟨L,len,_,keep⟩ := Fan.remove_all B (enum S.D) ndB (fun _ m => (sub _ m).1)
  let J := L.filter (· != a)
  let Y := fun i => i=a ∨ S.area a i
  have na : a ∉ J ++ enum (S.rim a) := by
    have r : ¬ S.rim a a := fun m => S.core.1.off _ da (marked m.1)
    simp [J,r]
  have cut := S.separator (J ++ enum (S.rim a)) Y (x:=a) (.inl rfl) na
    (fun i m => m.elim (fun e => .inl (e.symm ▸ da)) (fun e => .inr ⟨_,e⟩)) (by
      intro i j m e t
      simp only [J,List.mem_append,List.mem_filter,bne_iff_ne,mem,not_or] at t
      rcases m with rfl|m
      · rcases S.near e with d|r|h
        · have k := keep j (mem.mpr d) (fun b => (sub _ b).2 e)
          exact .inl (Classical.byContradiction (fun h => t.1 ⟨k,h⟩))
        · exact (t.2 r).elim
        exact .inr h
      exact (loc da m e).imp_right (fun h => h.resolve_left t.2))
  have le : J.length ≤ L.length := List.length_filter_le _ _
  rw [List.length_append] at cut
  have := S.one
  omega

theorem area_bound (da : S.D a) (m : S.area a x) :
    S.M.length ≤ (enum (S.rim a)).length+1 := by
  have nx : x ∉ a::enum (S.rim a) := by
    simp only [List.mem_cons,mem,not_or]
    exact ⟨fun e => not_core m (e.symm ▸ da),disjoint _ m⟩
  exact S.separator _ _ m nx (fun _ h => .inr ⟨_,h⟩) (by
    intro i j h e n
    simp only [List.mem_cons,mem,not_or] at n
    exact ((loc da h e).resolve_left n.1).resolve_left n.2)

theorem cover_core (S : Scene n) (L N : List (V n)) (small : L.length+N.length < S.M.length)
    (sub : ∀ i ∈ N, S.C.v i)
    (cover : ∀ a, S.D a → a ∉ L → ∀ i, S.rim a i → i ∈ N) :
    ∀ a, S.D a → a ∈ L := by
  intro a da
  apply Classical.byContradiction
  intro na
  let Y := fun i => ∃ t, S.D t ∧ t ∉ L ∧ (i=t ∨ S.area t i)
  have cut := S.separator (L++N) Y (x:=a) ⟨_,da,na,.inl rfl⟩
    (fun m => (List.mem_append.mp m).elim na (fun h => S.core.1.off _ da (sub _ h)))
    (by
      rintro i ⟨t,d,_,m⟩
      exact m.elim (fun eq => .inl (eq.symm ▸ d)) (fun m => .inr ⟨_,m⟩)) (by
      rintro i j ⟨t,d,nt,m⟩ e no
      simp only [List.mem_append,not_or] at no
      have nr : ¬ S.rim t j := fun h => no.2 (cover _ d nt _ h)
      rcases m with rfl|m
      · rcases S.near e with v|v|v
        · exact ⟨_,v,no.1,.inl rfl⟩
        · exact (nr v).elim
        exact ⟨_,d,nt,.inr v⟩
      exact ⟨_,d,nt,(loc d m e).imp_right (fun h => h.resolve_left nr)⟩)
  rw [List.length_append] at cut
  omega
end Scene
end LW.Block
