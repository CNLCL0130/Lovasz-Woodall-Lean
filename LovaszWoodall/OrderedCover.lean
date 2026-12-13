import LovaszWoodall.Integration
namespace LW
variable {n : Nat} {G : Graph n} {M L N : Matching n}
  {f g : Edge n} {a b : V n} {P : Trace n}

def EndOf (e : Edge n) (v : V n) := v=e.1 ∨ v=e.2
def SupportedBy (L : Matching n) (v : V n) := ∃ i ∈ L, EndOf i v
def CanFollow (G : Graph n) (e d : Edge n) :=
  ∀ v, EndOf e v → ∃ x y, Same d x y ∧ G.adj v x

def LinkedOrder (G : Graph n) (f : Edge n) : Matching n → Prop
  | [] => True
  | g :: T => CanFollow G f g ∧ LinkedOrder G g T

def CyclicOrder (G : Graph n) (L : Matching n) :=
  ∃ f T g a b, L=f::T ∧ T ≠ [] ∧ T.getLast? = some g ∧
    Same f a b ∧ LinkedOrder G f T ∧ (∀ v, EndOf g v → G.adj v a)

theorem ordered_path (h : IsMatching G M) (sub : ∀ i ∈ f::L, i ∈ M)
    (nd : (f::L).Nodup) (o : Same f a b) (links : LinkedOrder G f L)
    (last : (f::L).getLast? = some g) :
    ∃ v T, Path G.adj a v T ∧ EndOf g v ∧ Through (f::L) T ∧
      (∀ i, T.v i → SupportedBy (f::L) i) ∧ 2*(f::L).length ≤ T.size := by
  induction L generalizing f a b with
  | nil =>
    have e : f=g := by simpa using last
    subst g
    have m := sub f (by simp)
    obtain ⟨U,u,k,r⟩ := matching_path h m o
    have ne : a ≠ b := by
      have edge := h.1 _ m
      intro eq
      rcases o with ⟨l,w⟩|⟨l,w⟩ <;> rw [l,w,eq] at edge <;> exact G.ir _ edge
    refine ⟨_,_,u,r _ u.ends.2,?_,fun i v => ⟨_,by simp,r i v⟩,?_⟩
    · intro i mi
      simp at mi
      exact mi.symm ▸ k
    simpa using u.size_two ne
  | cons d T ih =>
    have m := sub f (by simp)
    obtain ⟨U,u,k,r⟩ := matching_path h m o
    obtain ⟨step,rest⟩ := (show CanFollow G f d ∧ LinkedOrder G d T from links)
    obtain ⟨x,y,ord,bx⟩ := step b (r _ u.ends.2)
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    have sub' : ∀ i ∈ d::T, i ∈ M := fun i mi => sub _ (List.mem_cons_of_mem _ mi)
    obtain ⟨v,Q,q,e,c,s,l⟩ := ih sub' nd' ord rest (by simpa only [List.getLast?_cons_cons] using last)
    have dis : Apart U.v Q.v := by
      intro i hi qi
      obtain ⟨j,mj,hj⟩ := s i qi
      have z := avoid_other h m (sub' _ mj) (fun eq => notin (eq ▸ mj)) r
      rcases hj with eq|eq
      · exact z.1 (eq ▸ hi)
      exact z.2 (eq ▸ hi)
    refine ⟨_,_,u.join q bx dis,e,?_,?_,?_⟩
    · intro i mi
      rcases List.mem_cons.mp mi with rfl|j
      · exact .inl k
      exact .inr (.inl (c i j))
    · intro i hi
      rcases (show U.v i ∨ Q.v i from hi) with z|z
      · exact ⟨f,by simp,r i z⟩
      obtain ⟨j,mj,hj⟩ := s i z
      exact ⟨_,List.mem_cons_of_mem _ mj,hj⟩
    have ne : a ≠ b := by
      have edge := h.1 _ m
      intro eq
      rcases o with ⟨l,w⟩|⟨l,w⟩ <;> rw [l,w,eq] at edge <;> exact G.ir _ edge
    have := u.size_two ne
    simp only [glue,List.length_cons] at *
    omega

theorem ordered_cycle (h : IsMatching G M) (sub : ∀ i ∈ L, i ∈ M)
    (nd : L.Nodup) (order : CyclicOrder G L) :
    ∃ C, Cycle G.adj C ∧ Through L C ∧ ∀ i, C.v i → SupportedBy L i := by
  obtain ⟨f,T,g,a,b,rfl,ne,last,o,links,closeEdge⟩ := order
  have pos := List.length_pos_iff.mpr ne
  have hl : (f::T).getLast? = some g := by
    cases T with
    | nil => contradiction
    | cons => exact List.getLast?_cons_cons.trans last
  obtain ⟨v,P,p,m,c,s,l⟩ := ordered_path h sub nd o links hl
  exact ⟨_,⟨_,_,_,p,closeEdge v m,by simp only [List.length_cons] at l; omega,rfl⟩,
    fun i mi => .inl (c i mi),s⟩

def OrderedCover (G : Graph n) (M : Matching n) :=
  (∃ L, M.Perm L ∧ CyclicOrder G L) ∨
  ∃ L N, M.Perm (L++N) ∧ CyclicOrder G L ∧ CyclicOrder G N

theorem kawa_ordered (h : IsMatching G M) (ord : OrderedCover G M) : Goal G M ∨ Two G M := by
  have nd := matching_nd h
  rcases ord with ⟨L,perm,order⟩|⟨L,N,perm,l,r⟩
  · obtain ⟨C,c,m,_⟩ := ordered_cycle h (fun _ a => perm.mem_iff.mpr a) (perm.nodup nd) order
    exact .inl ⟨_,c,fun i mi => m i (perm.mem_iff.mp mi)⟩
  have subL : ∀ i ∈ L, i ∈ M := fun _ a => perm.mem_iff.mpr (List.mem_append.mpr (.inl a))
  have subN : ∀ i ∈ N, i ∈ M := fun _ a => perm.mem_iff.mpr (List.mem_append.mpr (.inr a))
  obtain ⟨nl,nr,apart⟩ := List.pairwise_append.mp (perm.nodup nd)
  obtain ⟨C,c,cl,s⟩ := ordered_cycle h subL nl l
  obtain ⟨D,d,dr,t⟩ := ordered_cycle h subN nr r
  refine .inr ⟨_,_,c,d,?_,fun i mi =>
    (List.mem_append.mp (perm.mem_iff.mp mi)).imp (cl i) (dr i)⟩
  intro i ci di
  obtain ⟨f,mf,af⟩ := s _ ci
  obtain ⟨g,mg,ag⟩ := t _ di
  have ne : g ≠ f := (show f ≠ g from apart f mf g mg).symm
  obtain ⟨u,v,w,z⟩ := disjoint_matching h (subL _ mf) (subN _ mg) ne
  rcases ag with a|a <;> rcases af with b|b
  · exact u (a.symm.trans b)
  · exact v (a.symm.trans b)
  · exact w (a.symm.trans b)
  exact z (a.symm.trans b)
end LW

namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {a b : V n} {f : Edge n}

/-- All endpoints of different matching edges are mutually adjacent. -/
def CompletePairs (G : Graph n) (M : Matching n) :=
  ∀ i ∈ M, ∀ j ∈ M, i ≠ j → ∀ v, EndOf i v → ∀ w, EndOf j w → G.adj v w

theorem complete_order (mat : IsMatching G M) (k : 2 ≤ M.length)
    (c : CompletePairs G M) : OrderedCover G M := by
  have nd := matching_nd mat
  have aux : ∀ (i : Edge n) (L : Matching n), (i::L).Nodup →
      (∀ j ∈ i::L, j ∈ M) → LinkedOrder G i L := by
    intro i L
    induction L generalizing i with
    | nil => exact fun _ _ => trivial
    | cons j L ih =>
      intro d s
      obtain ⟨no,t⟩ := List.nodup_cons.mp d
      have r : ∀ e ∈ j::L, e ∈ M := fun e m => s _ (List.mem_cons_of_mem _ m)
      refine ⟨?_,ih j t r⟩
      intro v m
      have ne : i ≠ j := fun eq => no (by simp [eq])
      exact ⟨_,_,.inl ⟨rfl,rfl⟩,c i (s _ (by simp)) j (r _ (by simp)) ne v m _ (.inl rfl)⟩
  cases M with
  | nil => simp at k
  | cons i L =>
    have pos : 0 < L.length := by simp only [List.length_cons] at k; omega
    have ne := List.length_pos_iff.mp pos
    have last := List.getLast?_eq_getLast ne
    have m := List.mem_of_getLast? last
    have d : L.getLast ne ≠ i := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ m)
    refine .inl ⟨_,List.Perm.refl _,i,L,_,i.1,i.2,rfl,ne,last,.inl ⟨rfl,rfl⟩,
      aux i L nd (fun _ h => h),?_⟩
    exact fun v h => c _ (List.mem_cons_of_mem _ m) i (by simp) d v h _ (.inl rfl)

def ForcedPaths (G : Graph n) (M : Matching n) :=
  ∀ i ∈ M, ∀ j ∈ M, i ≠ j → ∀ v, EndOf i v → ∀ w, EndOf j w → ¬ G.adj v w →
    ∃ T, Path G.adj v w T ∧ Through M T

theorem maximal_paths (h : IsMatching G M) (mx : Maximal G M) : ForcedPaths G M := by
  intro i mi j mj d v vi w wj no
  have ne : v ≠ w := by
    obtain ⟨l,r,s,t⟩ := disjoint_matching h mj mi d
    intro eq
    subst w
    rcases vi with a|a <;> rcases wj with b|b
    · exact l (a.symm.trans b)
    · exact r (a.symm.trans b)
    · exact s (a.symm.trans b)
    exact t (a.symm.trans b)
  obtain ⟨u,o⟩ : ∃ u, Same i v u := by
    rcases vi with a|a
    · exact ⟨_,.inl ⟨a.symm,rfl⟩⟩
    exact ⟨_,.inr ⟨rfl,a.symm⟩⟩
  obtain ⟨T,p,off,rest⟩ := forced_tail mx h mi o ne no
  have vu : G.adj v u := by
    have e := h.1 _ mi
    rcases o with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at e; exact e
    rw [l,r] at e; exact G.sym e
  have sep : Apart (point v).v T.v := fun z e m => off ((show z=v from e) ▸ m)
  refine ⟨_,(Path.one _).join p vu sep,?_⟩
  intro g mg
  by_cases e : g=i
  · subst g; exact .inr (.inr o)
  exact .inr (.inl (rest _ mg e))

/-- A weaker starting point suffices for the corollary. This still
requires an existence theorem in the remaining case. -/
def SparseStart : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n}, Hyp G M → 3 ≤ M.length → Maximal G M →
    ¬ OrderedCover G M → ¬ CompletePairs G M → ForcedPaths G M → Half G M

theorem start_from_kawa (kawa : Kawarabayashi) : SparseStart := by
  intro n G M h k mx _ _ _
  exact two_to_half ((kawa h k).resolve_left mx.1)

theorem reduce_start (start : SparseStart) (main : Thm13) : LovaszWoodall := by
  intro n G M h
  by_cases k : 3 ≤ M.length
  · apply Classical.byContradiction
    intro no
    obtain ⟨H,s,mx⟩ := maximal_exists no
    have t := h.mono s
    apply mx.1
    apply main t k
    by_cases ord : OrderedCover H M
    · exact two_to_half ((kawa_ordered t.mat ord).resolve_left mx.1)
    exact start t k mx ord (fun c => ord (complete_order t.mat (by omega) c))
      (maximal_paths t.mat mx)
  exact small_v4 h (by omega)

theorem result_sparse (start : SparseStart) (multi : MultiGeometry)
    (border : BorderGeometry) (comp : ComparisonGeometry) : LovaszWoodall :=
  reduce_start start (main_geometry multi border comp)
end LW
