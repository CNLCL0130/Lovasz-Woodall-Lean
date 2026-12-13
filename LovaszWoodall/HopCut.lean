import LovaszWoodall.Bands
namespace LW.HopOne
open Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {a b t v x y : V n} {A B D : Region n} {f : Edge n}

def Separated (G : Graph n) (M : Matching n) (C : Trace n) (A B : Region n) :=
  ∀ i j, A i → B j → OnSegment G M C i j → i=j

theorem seg_sym (cy : Cycle G.adj C) (s : OnSegment G M C x y) :
    OnSegment G M C y x := segment_chain cy s (segment_self s.1)

theorem Separated.sym (h : Separated G M C A B) (cy : Cycle G.adj C) :
    Separated G M C B A := fun _ _ u w s => (h _ _ w u (seg_sym cy s)).symm

theorem Separated.sub (h : Separated G M C A B) {L R : Region n}
    (l : ∀ i, L i → A i) (r : ∀ j, R j → B j) : Separated G M C L R :=
  fun _ _ u w => h _ _ (l _ u) (r _ w)

theorem Band.ends (cy : Cycle G.adj C) (h : Band G M C A (x,y)) :
    ∃ i j, i ≠ j ∧ A i ∧ A j ∧ OnSegment G M C x i ∧ OnSegment G M C x j := by
  obtain ⟨i,j,P,mi,mj,p,sub,hit⟩ := h
  have ne : i ≠ j := by
    intro eq; subst j
    rcases peel p with ⟨_,rfl⟩|⟨_,_,q,_,o,_⟩
    · exact False.elim hit
    exact o q.ends.2
  have cx := (cy.inc (sub _ hit).1).1
  have go : ∀ {a b T}, Path G.adj a b T → (∀ e, T.e e → P.e e) →
      C.v b → OnSegment G M C b a := by
    intro a b T t m cb
    have ca : C.v a := by
      rcases peel t with ⟨rfl,_⟩|⟨c,V,q,_,_,rfl⟩
      · exact cb
      exact (cy.inc (sub (a,c) (m _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))).1).1
    exact seg_sym cy ⟨ca,cb,_,along t (fun f h => (sub _ (m _ h)).1)
      (fun f mf h => (sub _ (m _ h)).2 f mf (.inl ⟨rfl,rfl⟩))⟩
  obtain ⟨c,d,L,R,o,z,s,_,rfl⟩ := split_at_oriented p hit
  have left := go z (fun _ m => .inl m) cx
  have right := go (reversePath (s)) (fun _ m => .inr (.inl m)) (cy.inc (sub _ hit).1).2
  have xy : OnSegment G M C x y := by
    have e := sub _ hit
    have sep : Apart (point x).v (point y).v := by
      intro k l m
      have eq := (show k=x from l).symm.trans (show k=y from m)
      have adj := cy_adj cy e.1
      exact G.ir y (eq ▸ adj)
    exact ⟨cx,(cy.inc e.1).2,_,(Path.one _).join (.one _)
      ⟨⟨cy_adj cy e.1,e.2⟩,e.1⟩ sep⟩
  have xd := segment_chain cy (seg_sym cy xy) right
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,ne,mi,mj,left,xd⟩
  exact ⟨_,_,ne,mi,mj,xd,left⟩

theorem Band.excludes (cy : Cycle G.adj C) (h : Band G M C A (t,v))
    (sep : Separated G M C A B) (s : OnSegment G M C t x) : ¬ B x := by
  intro m
  obtain ⟨i,j,ne,l,r,p,q⟩ := h.ends cy
  exact ne ((sep _ _ l m (segment_chain cy p s)).trans
    (sep _ _ r m (segment_chain cy q s)).symm)

def Protect (G : Graph n) (M : Matching n) (C : Trace n) (A B : Region n)
    (e : Edge n) := (e ∈ M ∧ C.e e) ∨ Band G M C A e ∨ Band G M C B e

noncomputable def locks (G : Graph n) (M : Matching n) (C : Trace n) (A B : Region n) :=
  (pairs n).filter (fun e => decide (Protect G M C A B e))

theorem locked : f ∈ locks G M C A B ↔ Protect G M C A B f := by
  simp [locks,all_pairs f.1 f.2]

theorem unlocked (s : Street M C (x,y)) (l : ¬ Band G M C A (x,y))
    (r : ¬ Band G M C B (x,y)) : Free (locks G M C A B) x y := by
  intro e m o
  rcases locked.mp m with h|h|h
  · exact s.2 e h.1 o
  · rcases o with ⟨p,q⟩|⟨p,q⟩
    · exact l ((Prod.ext p q : e=(x,y)) ▸ h)
    exact l ((show Band G M C A (y,x) from (Prod.ext p q : e=(y,x)) ▸ h).flip')
  rcases o with ⟨p,q⟩|⟨p,q⟩
  · exact r ((Prod.ext p q : e=(x,y)) ▸ h)
  exact r ((show Band G M C B (y,x) from (Prod.ext p q : e=(y,x)) ▸ h).flip')

theorem cut_zone (cy : Cycle G.adj C) (u : Path G.adj a t U) (w : Path G.adj v b W)
    (d : Apart U.v W.v) (intact : Intact G M C A (glue U W t v))
    (cross : Band G M C A (t,v)) (sep : Separated G M C A B)
    (lower : ∀ i, D i → A i) (none : ∀ i, Zone M C U t i → ¬ D i)
    (z : Zone M C U t x) :
    ∃ L, Path G.adj a x L ∧ (∀ i, L.v i → U.v i) ∧
      ∀ e, Protect G M C D B e → (glue U W t v).e e → L.e e ∨ W.e e := by
  have free : ∀ i j, Zone M C U t i → Street M C (i,j) →
      Free (locks G M C D B) i j := by
    intro i j zi st
    apply unlocked st
    · intro h
      obtain ⟨k,m,l⟩ := band_end u w d (A:=D) (fun e o => intact e (o.mono lower)) h zi
      exact none k m l
    intro h
    have ct := (cy.inc cross.street.1).1
    obtain ⟨l,_,_,ml,_,s,_⟩ := h.ends cy
    exact cross.excludes cy sep (segment_chain cy (seg_sym cy (zi.seg cy ct)) s) ml
  have reach : WalkIn (locks G M C D B) U t x := by
    intro S ht step
    exact (z (fun i => Zone M C U t i ∧ S i) ⟨root,ht⟩
      (fun i j m e s => ⟨m.1.step e s,step _ _ m.2 e (free _ _ m.1 s)⟩)).2
  obtain ⟨L,l,sub,k⟩ := trim_free (reversePath u) reach
  refine ⟨_,reversePath l,sub,?_⟩
  intro e p edge
  rcases (show U.e e ∨ W.e e ∨ Same e t v from edge) with h|h|h
  · exact .inl (k _ (locked.mpr p) h)
  · exact .inr h
  exact (free _ _ root cross.street e (locked.mpr p) h).elim
end LW.HopOne
