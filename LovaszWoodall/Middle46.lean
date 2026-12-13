import LovaszWoodall.Run46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v i j : V n}
  {d : Strip S g x y} {G : Graph n} {M : Matching n} {C P Q : Trace n}

def Middle (S : Scene n) (x y i : V n) :=
  S.C.v i ∧ ¬ OnSegment S.G S.M S.C i x ∧ ¬ OnSegment S.G S.M S.C i y

theorem Middle.move (m : S.Middle x y i) (e : OnSegment S.G S.M S.C i j) :
    S.Middle x y j :=
  ⟨e.2.1,fun h => m.2.1 (segment_chain S.o.1 (seg_sym S.o.1 e) h),
    fun h => m.2.2 (segment_chain S.o.1 (seg_sym S.o.1 e) h)⟩

theorem Middle.part (m : S.Middle x y i) (h : S.Covered P x y) : P.v i :=
  (h _ m.1).resolve_right (fun t => t.elim (fun l => m.2.1 (seg_sym S.o.1 l))
    (fun l => m.2.2 (seg_sym S.o.1 l)))

theorem path_internal (p : Path G.adj x y P) (cy : Cycle G.adj C)
    (sub : ∀ f, P.e f → C.e f) (v : P.v i) (nx : i ≠ x) (ny : i ≠ y)
    (e : C.e (i,j)) : P.e (i,j) := by
  obtain ⟨a,b,ne,l,r⟩ := internal p v nx ny
  by_cases h : j=b
  · subst j; exact r
  rw [only_other cy (sub _ r) e (sub _ l) h ne]; exact l

theorem one_step (cy : Cycle G.adj C) (e : C.e (i,j)) (f : Free M i j) :
    OnSegment G M C i j := by
  have v := cy.inc e
  have t := cy_adj cy e
  have off : Apart (point i).v (point j).v := fun _ a b =>
    G.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
  exact ⟨v.1,v.2,_,(Path.one _).join (.one _) ⟨⟨t,f⟩,e⟩ off⟩

theorem Middle.transport (m : S.Middle x y i) (h : S.Covered P x y)
    (p : Path S.G.adj x y P) (sub : ∀ f, P.e f → S.C.e f)
    (cy : Cycle S.G.adj C) (vs : ∀ k, P.v k → C.v k) (es : ∀ f, P.e f → C.e f)
    (e : OnSegment S.G S.M C i j ∨ OnSegment S.G S.M S.C i j) :
    OnSegment S.G S.M S.C i j ∧ OnSegment S.G S.M C i j ∧
      ∃ T, Path (AlongFree S.M P) i j T := by
  let D : Graph n := {
    adj := AlongFree S.M P
    sym := fun a => ⟨path_flip_edge p a.1,fun _ t z => a.2 _ t (flip.mp z)⟩
    ir := fun k t => S.G.ir _ (path_adj p t.1) }
  let A : Region n := fun k => OnSegment S.G S.M S.C i k ∧ OnSegment S.G S.M C i k ∧
    ∃ T, Path D.adj i k T
  have step : ∀ k l, A k → (C.e (k,l) ∨ S.C.e (k,l)) → Free S.M k l → A l := by
    rintro k l ⟨s,t,T,q⟩ z f
    have u := m.move s
    have nx : k ≠ x := fun eq => u.2.1 (eq ▸ segment_self u.1)
    have ny : k ≠ y := fun eq => u.2.2 (eq ▸ segment_self u.1)
    have v := u.part h
    have e := z.elim (path_internal p cy es v nx ny) (path_internal p S.o.1 sub v nx ny)
    have a : D.adj k l := ⟨e,f⟩
    have off : Apart (point k).v (point l).v := fun _ i j =>
      D.ir l ((show k=l from Eq.trans (Eq.symm i) j) ▸ a)
    exact ⟨segment_chain S.o.1 (seg_sym S.o.1 s) (one_step S.o.1 (sub _ e) f),
      segment_chain cy (seg_sym cy t) (one_step cy (es _ e) f),
      path_chain (G:=D) q ((Path.one _).join (.one _) a off)⟩
  have start : A i := ⟨segment_self m.1,segment_self (vs _ (m.part h)),_,.one _⟩
  exact e.elim (fun z => seg_ind z start (fun _ _ k l => step _ _ k (.inl l)))
    (fun z => seg_ind z start (fun _ _ k l => step _ _ k (.inr l)))

theorem Swap.middle (r : Swap d a b) (m : r.scene.Middle x y i) : S.Middle x y i := by
  have t := fun j => Middle.transport (j:=j) (S:=r.scene) m r.covered d.p (fun _ e => .inl (.inl e))
    S.o.1 d.sub d.edge
  exact ⟨d.sub _ (m.part r.covered),fun h => m.2.1 (t _ (.inl h)).1,
    fun h => m.2.2 (t _ (.inl h)).1⟩

theorem Swap.back (r : Swap d a b) (m : S.Middle x y i) : r.scene.Middle x y i := by
  have t := fun j => Middle.transport (j:=j) m d.covered d.p d.edge r.om.1 (fun _ v => .inl v)
    (fun _ e => .inl (.inl e))
  exact ⟨.inl (m.part d.covered),fun h => m.2.1 (t _ (.inl h)).1,
    fun h => m.2.2 (t _ (.inl h)).1⟩
end LW.Block.Scene
