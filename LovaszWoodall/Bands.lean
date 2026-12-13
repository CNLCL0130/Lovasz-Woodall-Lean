import LovaszWoodall.OrderedCover
namespace LW.HopOne
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {a b c d t v x y : V n} {A B : Region n} {f : Edge n}

def Street (M : Matching n) (C : Trace n) (e : Edge n) :=
  C.e e ∧ Free M e.1 e.2

theorem Street.flip' (cy : Cycle G.adj C) (h : Street M C (a,b)) : Street M C (b,a) :=
  ⟨reverse_cycle cy h.1,fun _ m e => h.2 _ m (flip.mp e)⟩

def Band (G : Graph n) (M : Matching n) (C : Trace n) (A : Region n) (e : Edge n) :=
  ∃ a b P, A a ∧ A b ∧ Path G.adj a b P ∧ (∀ f, P.e f → Street M C f) ∧ P.e e

def Intact (G : Graph n) (M : Matching n) (C : Trace n) (A : Region n) (P : Trace n) :=
  ∀ e, Band G M C A e → P.e e

theorem Band.mono (h : Band G M C A f) (m : ∀ z, A z → B z) : Band G M C B f := by
  obtain ⟨i,j,P,a,b,p,s,e⟩ := h
  exact ⟨_,_,_,m _ a,m _ b,p,s,e⟩

theorem Band.street (h : Band G M C A f) : Street M C f := by
  obtain ⟨_,_,_,_,_,_,s,e⟩ := h
  exact s _ e

theorem Band.flip' (h : Band G M C A (a,b)) : Band G M C A (b,a) := by
  obtain ⟨i,j,P,l,r,p,s,e⟩ := h
  exact ⟨_,_,_,l,r,p,s,path_flip_edge p e⟩

def Inner (G : Graph n) (M : Matching n) (C : Trace n) (A : Region n) (v : V n) :=
  ∃ a b, a ≠ b ∧ Band G M C A (v,a) ∧ Band G M C A (v,b)

theorem Inner.mono (h : Inner G M C A v) (m : ∀ z, A z → B z) :
    Inner G M C B v := by
  obtain ⟨i,j,d,l,r⟩ := h
  exact ⟨i,j,d,l.mono m,r.mono m⟩

theorem Inner.not_end (p : Path G.adj a b P) (k : Intact G M C A P) :
    ¬ Inner G M C A a := by
  rintro ⟨i,j,d,l,r⟩
  exact d (path_unique p (k _ l) (k _ r))

theorem Inner.cross (u : Path G.adj a t U) (w : Path G.adj v b W)
    (dis : Apart U.v W.v) (k : Intact G M C A (glue U W t v))
    (h : Inner G M C A v) : Band G M C A (t,v) := by
  obtain ⟨i,j,d,l,r⟩ := h
  have step : ∀ i, Band G M C A (v,i) → W.e (v,i) ∨ Band G M C A (t,v) := by
    intro z hz
    rcases (show U.e (v,z) ∨ W.e (v,z) ∨ (v=t ∧ z=v) ∨ (v=v ∧ z=t) from k _ hz)
      with e|e|e|e
    · exact (dis _ (u.inc e).1 w.ends.1).elim
    · exact .inl e
    · exact (dis _ (e.1.symm ▸ u.ends.2) w.ends.1).elim
    exact .inr (e.2 ▸ hz.flip')
  rcases step i l with p|p
  · exact (step j r).resolve_left (fun q => d (path_unique w p q))
  exact p

def Zone (M : Matching n) (C U : Trace n) (t i : V n) :=
  ∀ S : Region n, S t → (∀ j k, S j → U.e (j,k) → Street M C (j,k) → S k) → S i

theorem root : Zone M C U t t := fun _ h _ => h

theorem Zone.step (h : Zone M C U t a) (e : U.e (a,b)) (s : Street M C (a,b)) :
    Zone M C U t b := fun S l r => r _ _ (h S l r) e s

theorem Zone.inU (h : Zone M C U t a) (u : Path G.adj x t U) : U.v a :=
  h U.v u.ends.2 (fun _ _ _ e _ => (u.inc e).2)

theorem Zone.seg (h : Zone M C U t a) (cy : Cycle G.adj C) (ct : C.v t) :
    OnSegment G M C t a := by
  apply h (fun i => OnSegment G M C t i) (segment_self ct)
  intro j k hj _ e
  have jk : OnSegment G M C j k := by
    have d : Apart (point j).v (point k).v := by
      intro i l r
      have eq := (show i=j from l).symm.trans (show i=k from r)
      have a := cy_adj cy e.1
      exact G.ir k (eq ▸ a)
    exact ⟨(cy.inc e.1).1,(cy.inc e.1).2,_,(Path.one j).join (.one k)
      ⟨⟨cy_adj cy e.1,e.2⟩,e.1⟩ d⟩
  exact segment_chain cy (segment_chain cy hj (segment_self ct)) jk

/-- In the path cut at tv, an intact arc touching the zone of t must
have an end in that zone. Two escapes would both use v. -/
theorem band_end (u : Path G.adj a t U) (w : Path G.adj v b W)
    (d : Apart U.v W.v) (keep : Intact G M C A (glue U W t v))
    (p : Band G M C A (x,y)) (z : Zone M C U t x) :
    ∃ i, Zone M C U t i ∧ A i := by
  obtain ⟨l,r,Q,hl,hr,q,sub,e⟩ := p
  have follow : ∀ i j, Zone M C U t i → Q.e (i,j) → Zone M C U t j ∨ j=v := by
    intro i j h edge
    have m := keep _ ⟨_,_,_,hl,hr,q,sub,edge⟩
    rcases (show U.e (i,j) ∨ W.e (i,j) ∨ (i=t ∧ j=v) ∨ (i=v ∧ j=t) from m)
      with k|k|k|k
    · exact .inl (h.step k (sub _ edge))
    · exact (d _ (h.inU u) (w.inc k).1).elim
    · exact .inr k.2
    exact (d _ (h.inU u) (k.1.symm ▸ w.ends.1)).elim
  have travel : ∀ {i j T}, Path G.adj i j T → (∀ f, T.e f → Q.e f) →
      Zone M C U t i ∨ i=v → Zone M C U t j ∨ T.v v := by
    intro i j T h
    induction h with
    | one => exact fun _ m => m.imp_right Eq.symm
    | @join i j k m L R p s _ _ left right =>
      intro inc start
      rcases left (fun _ e => inc _ (.inl e)) start with h|h
      · have step := follow j k h (inc _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))
        exact (right (fun _ e => inc _ (.inr (.inl e))) step).imp_right Or.inr
      exact .inr (.inl h)
  obtain ⟨i,j,L,R,o,h,k,sep,rfl⟩ := splitEdge q e
  have yz := follow _ _ z e
  have mem : (Zone M C U t i ∨ i=v) ∧ (Zone M C U t j ∨ j=v) := by
    rcases (show (x=i ∧ y=j) ∨ (x=j ∧ y=i) from o) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.inl z,yz⟩
    exact ⟨yz,.inl z⟩
  rcases travel (reversePath h) (fun _ m => .inl m) mem.1 with lz|lv
  · exact ⟨_,lz,hl⟩
  exact ⟨_,(travel k (fun _ m => .inr (.inl m)) mem.2).resolve_right (sep _ lv),hr⟩
end LW.HopOne
