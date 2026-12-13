import LovaszWoodall.Capacity46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v i j : V n} {P : Trace n}
  {d : Strip S g x y}

theorem no_cross (du : S.D u) (c : S.C.v x) : Free S.M x u := by
  intro f m o
  rcases S.o.2.1 f m with e|z
  · have t := S.o.1.inc e
    exact S.core.1.off _ du (o.elim (fun h => h.2 ▸ t.2) (fun h => h.1 ▸ t.1))
  exact o.elim (fun h => z.1 (h.1.symm ▸ c)) (fun h => z.2 (h.2.symm ▸ c))

theorem extend_gap {G : Graph n} {M : Matching n} {C : Trace n}
    (p : Path G.adj a b P) (e : G.adj x a) (off : ¬ P.v x)
    (f : Free M x a) (link : C.e (x,a)) (cy : Cycle G.adj C)
    (sub : ∀ i, P.e i → C.e i) (none : ∀ i ∈ M, ¬ P.e i) (m : P.v u) :
    OnSegment G M C x u := by
  have l := (along p sub none)
  have h := (Path.one _).join l (b:=x) ⟨⟨e,f⟩,link⟩
    (fun j v k => off ((show j=x from v) ▸ k))
  have t : C.v u := by
    obtain ⟨_,q⟩ := start_restrict h (.inr m)
    have aux : ∀ {i j Q}, Path (fun i j => Minus G M i j ∧ C.e (i,j)) i j Q → C.v i → C.v j := by
      intro i j Q z
      induction z with
      | one => exact id
      | join _ _ a _ _ r => exact fun _ => r (cy.inc a.2).2
    exact aux q (cy.inc link).1
  exact ⟨(cy.inc link).1,t,start_restrict h (.inr m)⟩

def Covered (S : Scene n) (P : Trace n) (x y : V n) :=
  ∀ i, S.C.v i → P.v i ∨ OnSegment S.G S.M S.C x i ∨ OnSegment S.G S.M S.C y i

theorem Strip.covered (d : Strip S g x y) : S.Covered d.P x y := by
  intro i m
  rcases d.all _ m with l|r|z
  · exact .inr (.inl (d.l.seg S.o.1 l))
  · exact .inr (.inr (d.r.seg S.o.1 r))
  exact .inl z

theorem Swap.covered (r : Swap d a b) : r.scene.Covered d.P x y := by
  have only : ∀ i ∈ S.M, r.Q.e i → i=S.f := by
    intro i m e
    exact S.o.2.2.2 i m (fun k => S.core.1.off _ (r.sub _ (r.q.inc e).1) (S.o.1.inc k).1)
  have sep := r.common_path.1
  have fx := no_cross (r.sub _ r.q.ends.1) (d.sub _ d.p.ends.1)
  have fy := no_cross (r.sub _ r.q.ends.2) (d.sub _ d.p.ends.2)
  intro i m
  rcases (show d.P.v i ∨ r.Q.v i from m) with z|z
  · exact .inl z
  right
  have cy := r.om.1
  have l : r.scene.C.e (x,a) := .inr (.inl ⟨rfl,rfl⟩)
  have k : r.scene.C.e (y,b) := .inl (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  have ed : ∀ j, r.Q.e j → r.scene.C.e j := fun _ e => .inl (.inr (.inl e))
  have nx : ¬ r.Q.v x := fun v => sep _ d.p.ends.1 (r.sub _ v)
  have ny : ¬ r.Q.v y := fun v => sep _ d.p.ends.2 (r.sub _ v)
  obtain ⟨s,t,U,W,o,p,q,dis,eq⟩ := splitEdge r.q r.hit
  rw [eq] at only z ed nx ny
  rcases (show U.v i ∨ W.v i from z) with h|h
  · left
    apply extend_gap p r.xa (fun v => nx (.inl v)) fx l cy (fun _ v => ed _ (.inl v)) _ h
    intro j m e
    have same : Same j s t := (only j m (.inl e)).symm ▸ o
    exact dis _ (same.elim (fun h => h.2 ▸ (p.inc e).2) (fun h => h.1 ▸ (p.inc e).1)) q.ends.1
  right
  apply extend_gap (reversePath q) (S.G.sym r.by') (fun v => ny (.inr v)) fy k cy
    (fun _ v => ed _ (.inr (.inl v))) _ h
  intro j m e
  have same : Same j s t := (only j m (.inr (.inl e))).symm ▸ o
  exact dis _ p.ends.2 (same.elim (fun h => h.1 ▸ (q.inc e).1) (fun h => h.2 ▸ (q.inc e).2))

theorem reserve_path (h : S.Covered P x y) (cx : S.Common x) (px : P.v x)
    (m : S.Reserve x y i) : P.v i := by
  obtain ⟨a,da,r⟩ := m.1
  rcases h _ (marked r.1) with v|v|v
  · exact v
  · exact cx.only da (adjacent_mark da r.1) v ▸ px
  exact (m.2.1 v).elim

theorem Covered.flip (h : S.Covered P x y) : S.Covered P y x :=
  fun i m => (h _ m).imp_right Or.symm

theorem Swap.compare (r : Swap d a b) (cu : S.Common u) (cu' : r.scene.Common u)
    (ord : (u=x ∧ v=y) ∨ (u=y ∧ v=x))
    (l : ∃ t, S.D t ∧ S.G.adj t v)
    (k : ∃ t, r.E t ∧ S.G.adj t v) : False := by
  let A := S.Reserve u v
  let B := r.scene.Reserve u v
  have sub : ∀ i, d.P.v i → r.scene.C.v i := fun _ m => .inl m
  have ed : ∀ i, d.P.e i → r.scene.C.e i := fun _ m => .inl (.inl m)
  have pv : d.P.v v := ord.elim (fun e => e.2.symm ▸ d.p.ends.2) (fun e => e.2.symm ▸ d.p.ends.1)
  have pu : d.P.v u := ord.elim (fun e => e.1.symm ▸ d.p.ends.1) (fun e => e.1.symm ▸ d.p.ends.2)
  obtain ⟨t,dt,tv⟩ := l
  obtain ⟨s,ds,sv⟩ := k
  have lo : score S.C S.M ≤ (enum A).length := reserve_lower cu (d.sub _ pv) dt tv
  have ro : score r.scene.C r.scene.M ≤ (enum B).length := reserve_lower cu' (sub _ pv) ds sv
  have size : score r.scene.C r.scene.M + 1 = S.M.length := r.scene.one
  have cv : S.Covered d.P u v ∧ r.scene.Covered d.P u v := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨d.covered,r.covered⟩
    exact ⟨d.covered.flip,r.covered.flip⟩
  have ends : ∀ j, j=x ∨ j=y → j=u ∨ j=v := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun _ m => m
    exact fun _ m => m.symm
  obtain ⟨L,len,all,_⟩ := path_rows (M:=S.M) d.p (fun _ m => m) (fun _ m => m)
  have small : ∀ z ∈ L, Limited z A B := by
    intro z _
    apply combine z (row_capacity (S:=S) (z.lift d.sub d.edge) (A:=A) (fun _ m => m.1))
      (row_capacity (S:=r.scene) (z.lift sub ed) (A:=B) (fun _ m => m.1))
    intro i j vi vj mi mj
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,p⟩ := z.connect d.p vi vj
    obtain ⟨h⟩ := retained_ring d.p r.common_path.1 r.common_path.2.1 r.disjoint
      r.common_path.2.2 p ne (fun _ e => mi.2.2 _ (ends _ e)) (fun _ e => mj.2.2 _ (ends _ e))
    exact S.mx.1 (ring_cycle h)
  have empty : ∀ z ∈ L, z.P.v v → ∀ i, z.P.v i → ¬ A i ∧ ¬ B i := by
    intro z _ hv i m
    exact ⟨fun h => h.2.1 ((z.lift d.sub d.edge).seg S.o.1 hv m),
      fun h => h.2.1 ((z.lift sub ed).seg r.om.1 hv m)⟩
  obtain ⟨U,W,_,lt,h⟩ := capacity L small empty
  have lt' := lt (all _ pv)
  have la : (enum A).length ≤ U.length := by
    apply length_le (nd _)
    intro i m
    obtain ⟨z,hz,t⟩ := all i (reserve_path cv.1 cu pu (mem.mp m))
    exact (h _ hz _ t).1 (mem.mp m)
  have lb : (enum B).length ≤ W.length := by
    apply length_le (nd _)
    intro i m
    obtain ⟨z,hz,t⟩ := all i (reserve_path cv.2 cu' pu (mem.mp m))
    exact (h _ hz _ t).2 (mem.mp m)
  have := S.one; have := d.fewer
  omega

theorem Swap.no_common (r : Swap d a b) (min : FixedMin S.G S.M S.f S.C) :
    ¬ S.Common x ∧ ¬ S.Common y := by
  obtain ⟨l,k⟩ := r.ends min
  exact ⟨fun h => r.compare h (r.left_common min h) (.inl ⟨rfl,rfl⟩)
    ⟨_,r.sub _ r.q.ends.2,r.by'⟩ ⟨_,k,cy_adj S.o.1 d.r.link⟩,
    fun h => r.compare h (r.right_common min h) (.inr ⟨rfl,rfl⟩)
    ⟨_,r.sub _ r.q.ends.1,S.G.sym r.xa⟩ ⟨_,l,cy_adj S.o.1 d.l.link⟩⟩
#print axioms Swap.no_common
end LW.Block.Scene
