import LovaszWoodall.Charges
namespace LW.Block.Scene
open Classical HopOne
variable {n : Nat} {S : Scene n} {a b x : V n} {L : List (Cell S)} {T : Allocation S L}

def Pair (S : Scene n) (a b : V n) := S.D a ∧ S.D b ∧ a ≠ b ∧ ∀ z, S.D z → z=a ∨ z=b

theorem Pair.flip (p : S.Pair a b) : S.Pair b a :=
  ⟨p.2.1,p.1,p.2.2.1.symm,fun i m => (p.2.2.2 i m).symm⟩

theorem Pair.length (p : S.Pair a b) : (enum S.D).length=2 :=
  Nat.le_antisymm (length_le (R:=[a,b]) (nd S.D)
    (fun i m => by simpa using p.2.2.2 i (mem.mp m))) S.two

theorem Tight.pair (t : Tight S L T) (no : ¬ Shared S.G S.f) : S.Pair S.f.1 S.f.2 := by
  refine ⟨S.core.1.left,S.core.1.right,S.ne,?_⟩
  intro i m
  by_cases l : i=S.f.1
  · exact .inl l
  right
  exact Classical.byContradiction (fun r =>
    no ⟨i,t.clique _ _ S.core.1.left m (Ne.symm l),t.clique _ _ S.core.1.right m (Ne.symm r)⟩)

theorem bridge (p : S.Pair S.f.1 S.f.2) : IsBridge S.G S.C S.f := by
  intro P path avoid
  let Y := fun i => i=S.f.1 ∨ S.wing S.f.1 i
  have go : ∀ {i j Q}, Path (Minus S.G [S.f]) i j Q → Apart Q.v S.C.v → Y i → Y j := by
    intro i j Q q
    induction q with
    | one => exact fun _ h => h
    | @join i u v j U W l r e _ left right =>
      intro off h
      have t := left (fun _ m => off _ (.inl m)) h
      apply right (fun _ m => off _ (.inr m))
      have nv := off _ (.inr r.ends.1)
      by_cases d : S.D v
      · rcases p.2.2.2 v d with eq|eq
        · exact .inl eq
        rcases t with t|t
        · exact (e.2 _ (List.mem_singleton.mpr rfl) (.inl ⟨t.symm,eq.symm⟩)).elim
        have w := Board.touch_near (H:=S.aux) (a:=v) t.1 e.1
        exact (distinct p.1 p.2.1 p.2.2.1 _ t (eq ▸ w)).elim
      right
      rcases t with eq|t
      · exact Board.touch_near (H:=S.aux) ⟨nv,d⟩ (eq ▸ S.G.sym e.1)
      exact Board.touch_extend t ⟨nv,d⟩ (S.G.sym e.1)
  exact (go path avoid (.inl rfl)).elim (Ne.symm S.ne) (fun t => t.1.2 p.2.1)

theorem Tight.border (t : Tight S L T) (p : S.Pair a b) :
    ∃ B : Border45 S.G S.M a b, B.F=enum (S.rim a) ∧ B.X=enum (S.area a) := by
  have size := t.size a p.1
  have := p.length
  have := S.one
  obtain ⟨z,cz,nz,k⟩ := S.unused (enum (S.rim a)) (by omega)
  refine ⟨⟨enum (S.area a),enum (S.rim a),nd _,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i mi; simpa using (away (S:=S) (a:=a) mi)
  · exact fun i m h => disjoint _ (mem.mp h) (mem.mp m)
  · exact fun h => S.core.1.off _ p.1 (marked (mem.mp h).1)
  · intro w m v e
    simp only [mem]
    exact loc p.1 (mem.mp m) e
  · intro i e
    simp only [mem]
    rcases S.near e with d|d|d
    · rcases p.2.2.2 i d with eq|eq
      · exact (S.G.ir a (eq ▸ e)).elim
      exact .inr (.inr eq)
    · exact .inr (.inl d)
    exact .inl d
  exact ⟨z,fun eq => S.core.1.off _ p.1 (eq ▸ cz),fun eq => S.core.1.off _ p.2.1 (eq ▸ cz),
    fun m => nz _ (mem.mp m),k⟩

theorem Tight.rim_adj (t : Tight S L T) (p : S.Pair a b) (o : Same S.f a b)
    (m : S.rim a x) : S.G.adj a x := by
  have size := t.size a p.1
  have := p.length
  have := S.one
  obtain ⟨B,eq,_⟩ := t.border p
  have na : a ∉ B.X := by
    have r := B.away _ S.mf
    rcases o with ⟨l,_⟩|⟨_,l⟩
    · exact l ▸ r.1
    exact l ▸ r.2
  have len : B.F.length + 1 ≤ S.M.length := by rw [eq]; omega
  obtain ⟨ac,sx⟩ := B.adj S.h S.mx na len
  exact frontier_complete S.h S.mx S.mf o len B.nd B.away B.dis B.sf ac sx B.loc B.near x
    (by rw [eq]; exact mem.mpr m)

theorem Tight.no_single (t : Tight S L T) (no : ¬ Shared S.G S.f) : T.common=[] := by
  have p := t.pair no
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i mi
  have m : ∀ a, S.D a → S.rim a i := fun a d =>
    mem.mp ((t.perm a d).mem_iff.mpr (List.mem_append.mpr (.inr mi)))
  exact no ⟨i,t.rim_adj p (.inl ⟨rfl,rfl⟩) (m _ p.1),
    t.rim_adj p.flip (.inr ⟨rfl,rfl⟩) (m _ p.2.1)⟩

theorem divide (p : S.Pair a b) (full : ∀ r ∈ L, Big S r) :
    ∃ R B, L.Perm (R++B) ∧ (∀ r ∈ R, Double S a r) ∧ (∀ r ∈ B, Double S b r) := by
  induction L with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp,by simp⟩
  | cons r L ih =>
    obtain ⟨R,B,h,m,k⟩ := ih (fun _ z => full _ (List.mem_cons_of_mem _ z))
    obtain ⟨c,d,u⟩ := full r (by simp)
    rcases p.2.2.2 _ d with eq|eq
    · exact ⟨r::R,B,h.cons r,by simpa using And.intro (eq ▸ u : Double S a r) m,k⟩
    exact ⟨R,r::B,(h.cons r).trans List.perm_middle.symm,m,
      by simpa using And.intro (eq ▸ u : Double S b r) k⟩

theorem rim_budget
    (cover : ∀ i, S.rim a i → ∃ r ∈ L, r.P.v i) :
    (enum (S.rim a)).length ≤ 2*L.length := by
  have aux : ∀ K : List (Cell S), ∃ U : List (V n), U.length ≤ 2*K.length ∧
      ∀ r ∈ K, ∀ i, r.P.v i → S.rim a i → i ∈ U := by
    intro K
    induction K with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons r K ih =>
      obtain ⟨U,u,m⟩ := ih
      by_cases h : ∃ i, r.P.v i ∧ S.rim a i
      · obtain ⟨i,l,b⟩ := h
        obtain ⟨x,y,_,_,_,_,all⟩ := two_rims r l b
        refine ⟨x::y::U,by simp only [List.length_cons]; omega,?_⟩
        intro t e j z k
        rcases List.mem_cons.mp e with rfl|w
        · exact (all _ z k).elim (fun eq => by simp [eq]) (fun eq => by simp [eq])
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (m _ w j z k))
      refine ⟨U,by simp only [List.length_cons]; omega,?_⟩
      intro t e j z k
      rcases List.mem_cons.mp e with rfl|w
      · exact (h ⟨_,z,k⟩).elim
      exact m _ w j z k
  obtain ⟨U,u,h⟩ := aux L
  apply Nat.le_trans _ u
  apply length_le (nd _)
  intro i m
  obtain ⟨r,k,z⟩ := cover i (mem.mp m)
  exact h _ k i z (mem.mp m)

theorem make_borders (S : Scene n) (no : ¬ Shared S.G S.f) :
    Nonempty (Borders45 S.G S.M S.C S.f) := by
  obtain ⟨L,len,all,perm⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  have t := tight T len all
  have p := t.pair no
  obtain ⟨R,B,h,r,b⟩ := divide p (T.full (t.no_single no))
  obtain ⟨A,ae,_⟩ := t.border p
  obtain ⟨D,de,_⟩ := t.border p.flip
  have split : ∀ i, S.C.v i → (∃ u ∈ R, u.P.v i) ∨ (∃ u ∈ B, u.P.v i) := by
    intro i v
    obtain ⟨u,m,k⟩ := all i v
    exact (List.mem_append.mp (h.mem_iff.mp m)).elim
      (fun j => .inl ⟨_,j,k⟩) (fun j => .inr ⟨_,j,k⟩)
  refine ⟨⟨bridge p,A,D,R.map Row.ends,B.map Row.ends,0,?_,?_,?_,by simp,?_,?_,?_,?_⟩⟩
  · have := h.length_eq
    simp only [List.length_append] at this
    simp only [List.length_map]; omega
  · rw [ae,List.length_map,Nat.add_zero]
    apply rim_budget
    intro i m
    apply (split i (marked m.1)).resolve_right
    rintro ⟨u,j,k⟩
    exact S.ne ((b _ j).unique p.2.1 p.1 k m)
  · rw [de,List.length_map,Nat.add_zero]
    apply rim_budget
    intro i m
    apply (split i (marked m.1)).resolve_left
    rintro ⟨u,j,k⟩
    exact S.ne ((r _ j).unique p.1 p.2.1 k m).symm
  · intro _
    change (usedEnds S.f S.M).Perm (ends R ++ ends B)
    rw [← ends_append]
    exact perm.trans ((h.map Row.ends).flatMap_right _)
  · intro i m
    obtain ⟨u,j,rfl⟩ := List.mem_map.mp m
    rw [ae]
    exact ⟨(r _ j).twin u.p.ends.1,(r _ j).twin u.p.ends.2⟩
  · intro i m
    obtain ⟨u,j,rfl⟩ := List.mem_map.mp m
    rw [de]
    exact ⟨(b _ j).twin u.p.ends.1,(b _ j).twin u.p.ends.2⟩
  intro _ i v
  rw [ae,de]
  rcases split i v with ⟨u,j,k⟩|⟨u,j,k⟩
  · exact .inl ((r _ j).twin k)
  exact .inr ((b _ j).twin k)
end LW.Block.Scene

namespace LW
theorem border_verified : BorderGeometry := by
  intro n G M C f h k mx b mf o no
  obtain ⟨l,r⟩ := (o.2.1 f mf).resolve_left o.2.2.1
  obtain ⟨D,d⟩ := Block.maximal (h.mat.1 _ mf) l r
  exact Block.Scene.make_borders ⟨G,M,C,f,D,h,k,mx,b,mf,o,d⟩ no

theorem main_after_border (multi : MultiGeometry) (comp : ComparisonGeometry) : Thm13 :=
  main_geometry multi border_verified comp

theorem result_after_border (kawa : Kawarabayashi) (multi : MultiGeometry)
    (comp : ComparisonGeometry) : LovaszWoodall :=
  result_geometry kawa multi border_verified comp

theorem sparse_after_border (start : SparseStart) (multi : MultiGeometry)
    (comp : ComparisonGeometry) : LovaszWoodall :=
  result_sparse start multi border_verified comp
#print axioms border_verified
#print axioms result_after_border
end LW
