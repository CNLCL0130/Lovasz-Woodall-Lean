import LovaszWoodall.Reserve46
namespace LW.Block
open HopOne Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {P C : Trace n} {x y a b i j : V n}
  {A B : Region n} {S : Scene n} {g : Edge n}

def Row.lift (r : Row G M P) (sub : ∀ i, P.v i → C.v i) (e : ∀ i, P.e i → C.e i) :
    Row G M C := ⟨_,_,_,r.p,fun _ m => sub _ (r.inside _ m),
      fun _ m => ⟨e _ (r.street _ m).1,(r.street _ m).2⟩⟩

theorem Row.connect (r : Row G M P) (p : Path G.adj a b P) (u : r.P.v i) (v : r.P.v j) :
    ∃ Q, Path (AlongFree M P) i j Q := by
  let D : Graph n := {
    adj := AlongFree M P
    sym := by
      intro i j h
      obtain ⟨x,y,U,W,o,_,_,_,eq⟩ := splitEdge p h.1
      refine ⟨?_,fun _ m e => h.2 _ m (flip.mp e)⟩
      rw [eq]
      exact .inr (.inr (o.elim (fun m => .inr ⟨m.2,m.1⟩) (fun m => .inl ⟨m.2,m.1⟩)))
    ir := fun i h => G.ir i (path_adj p h.1) }
  have t : Path D.adj r.a r.b r.P := (along (M:=M) r.p (fun _ e => (r.street _ e).1)
    (fun f m h => (r.street _ h).2 f m (.inl ⟨rfl,rfl⟩))).mono (fun _ _ h => ⟨h.2,h.1.2⟩)
  obtain ⟨_,l⟩ := start_restrict t u
  obtain ⟨_,k⟩ := start_restrict t v
  exact path_chain (G:=D) (reversePath l) k

namespace Scene
variable {d : Strip S g x y}

theorem Strip.fewer (d : Strip S g x y) : score d.P S.M + 1 ≤ score S.C S.M := by
  have ng : ¬ d.P.e g := fun e => d.left _ d.l.p.ends.1 (d.p.inc e).1
  have nf : ¬ d.P.e S.f := fun e => S.o.2.2.1 (d.edge _ e)
  have l := count_le d.P S.M
  have := S.one
  have lt : score d.P S.M ≠ S.M.length := fun e => ng (full_iff.mp e _ d.mg)
  have ne : score d.P S.M + 1 ≠ S.M.length := by
    intro e
    obtain ⟨_,_,_,h⟩ := missing e
    exact S.o.2.2.1 (((h _ d.mg ng).trans (h _ S.mf nf).symm) ▸ d.seen)
  omega

theorem row_capacity (r : Row S.G S.M S.C) (h : ∀ i, A i → S.Mark i) :
    ∃ L : List (V n), L.length ≤ 2 ∧ ∀ i, r.P.v i → A i → i ∈ L := by
  by_cases m : ∃ i, r.P.v i ∧ A i
  · obtain ⟨i,v,t⟩ := m
    obtain ⟨a,da,k⟩ := h _ t
    obtain ⟨j,l,_,_,_,_,all⟩ := two_rims r v k
    refine ⟨[j,l],by simp,?_⟩
    intro z w u
    obtain ⟨b,db,e⟩ := h _ u
    by_cases eq : a=b
    · subst b; simpa using all _ w e
    have zz := separate da db eq _ _ k.1 e.1 (r.seg S.o.1 v w)
    subst z; simpa using all _ v k
  exact ⟨[],by simp,fun i v t => (m ⟨i,v,t⟩).elim⟩

def Limited (r : Row G M P) (A B : Region n) :=
  ∃ L R : List (V n), L.length + R.length ≤ 2 ∧
    (∀ i, r.P.v i → A i → i ∈ L) ∧ (∀ i, r.P.v i → B i → i ∈ R)

theorem combine (r : Row G M P)
    (l : ∃ L : List (V n), L.length ≤ 2 ∧ ∀ i, r.P.v i → A i → i ∈ L)
    (k : ∃ L : List (V n), L.length ≤ 2 ∧ ∀ i, r.P.v i → B i → i ∈ L)
    (eq : ∀ i j, r.P.v i → r.P.v j → A i → B j → i=j) : Limited r A B := by
  by_cases h : ∃ i, r.P.v i ∧ A i
  · obtain ⟨i,v,t⟩ := h
    by_cases u : ∃ j, r.P.v j ∧ B j
    · obtain ⟨j,w,z⟩ := u
      exact ⟨[j],[i],by simp,fun _ m a => List.mem_singleton.mpr (eq _ _ m w a z),
        fun _ m b => List.mem_singleton.mpr (eq _ _ v m t b).symm⟩
    obtain ⟨L,h,a⟩ := l
    exact ⟨L,[],by simpa using h,a,fun _ m b => (u ⟨_,m,b⟩).elim⟩
  obtain ⟨R,u,b⟩ := k
  exact ⟨[],R,by simpa using u,fun _ m a => (h ⟨_,m,a⟩).elim,b⟩

theorem capacity (L : List (Row G M P)) (small : ∀ r ∈ L, Limited r A B)
    (empty : ∀ r ∈ L, r.P.v y → ∀ i, r.P.v i → ¬ A i ∧ ¬ B i) :
    ∃ U W : List (V n), U.length + W.length ≤ 2*L.length ∧
      ((∃ r ∈ L, r.P.v y) → U.length + W.length < 2*L.length) ∧
      ∀ r ∈ L, ∀ i, r.P.v i → (A i → i ∈ U) ∧ (B i → i ∈ W) := by
  induction L with
  | nil => exact ⟨[],[],by simp⟩
  | cons r L ih =>
    obtain ⟨U,W,le,lt,h⟩ := ih (fun _ m => small _ (List.mem_cons_of_mem _ m))
      (fun _ m => empty _ (List.mem_cons_of_mem _ m))
    by_cases v : r.P.v y
    · refine ⟨U,W,by simp only [List.length_cons]; omega,fun _ => by simp only [List.length_cons]; omega,?_⟩
      intro j m i w
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨a,b⟩ := empty _ (List.mem_cons_self ..) v _ w
        exact ⟨fun e => (a e).elim,fun e => (b e).elim⟩
      exact h _ m _ w
    obtain ⟨D,E,t,d,e⟩ := small _ (List.mem_cons_self ..)
    refine ⟨D++U,E++W,by simp only [List.length_append,List.length_cons]; omega,?_,?_⟩
    · rintro ⟨j,m,w⟩
      have := lt ⟨j,(List.mem_cons.mp m).resolve_left (fun eq => v (eq ▸ w)),w⟩
      simp only [List.length_append,List.length_cons]; omega
    intro j m i w
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨fun a => List.mem_append.mpr (.inl (d _ w a)),fun b => List.mem_append.mpr (.inl (e _ w b))⟩
    exact ⟨fun a => List.mem_append.mpr (.inr ((h _ m _ w).1 a)),
      fun b => List.mem_append.mpr (.inr ((h _ m _ w).2 b))⟩
end Scene
end LW.Block
