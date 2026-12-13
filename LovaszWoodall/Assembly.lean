import LovaszWoodall.Switch
namespace LW
variable {n : Nat} {G : Graph n} {M N : Matching n} {u : Choice G M}
  {f g : Edge n} {C P Q : Trace n}

/- An arbitrary stored orientation does not constrain the final two edges. -/
theorem path_flip_edge {a b x y : V n} {R : Rel n} (p : Path R x y P) :
    P.e (a,b) → P.e (b,a) := by
  induction p with
  | one => exact fun h => False.elim h
  | @join x z w y U W r s _ _ i j =>
    intro h
    change U.e (a,b) ∨ W.e (a,b) ∨ Same (a,b) z w at h
    rcases h with h|h|⟨l,t⟩|⟨l,t⟩
    · exact Or.inl (i h)
    · exact Or.inr (Or.inl (j h))
    · exact Or.inr (Or.inr (Or.inr ⟨t,l⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t,l⟩))

def Represents (N M : Matching n) := ∀ f ∈ M, ∃ g ∈ N, Same f g.1 g.2
theorem transfer (rep : Represents N M) (goal : Goal G N) : Goal G M := by
  obtain ⟨C,cy,cov⟩ := goal
  refine ⟨C,cy,?_⟩
  rintro ⟨a,b⟩ h
  obtain ⟨⟨x,y⟩,m,t⟩ := rep _ h
  change (a = x ∧ b = y) ∨ (a = y ∧ b = x) at t
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cov _ m
  · obtain ⟨c,d,P,p,_,_,rfl⟩ := cy
    have e : P.e (b,a) ∨ Same (b,a) c d := cov _ m
    rcases e with l|⟨l,k⟩|⟨l,k⟩
    · exact Or.inl (path_flip_edge p l)
    · exact Or.inr (Or.inr ⟨k,l⟩)
    · exact Or.inr (Or.inl ⟨k,l⟩)

/- The actual obstruction in the same-direction case of 4.9. P runs
   from x_b(f) to z; Q from f_b backwards to g_a. -/
structure WrongWay (u : Choice G M) (X F T : V n) where
  z : V n
  P : Trace n
  Q : Trace n
  p : Path G.adj X z P
  q : Path G.adj F T Q
  insideP : ∀ v, P.v v → u.cyc.v v
  insideQ : ∀ v, Q.v v → u.cyc.v v
  dis : Apart P.v Q.v
  wrong : G.adj z F
  retained : ∀ e ∈ M, e ≠ u.edge → P.e e ∨ Q.e e

theorem wrong_ring {a b X F T : V n} (h : Hyp G M)
    (order : Same u.edge a b) (tx : G.adj a T) (bx : G.adj b X)
    (r : WrongWay u X F T) : Nonempty (Ring G M) := by
  have e := h.mat.1 u.edge u.inside
  have ends : G.adj a b ∧ ¬ u.cyc.v a ∧ ¬ u.cyc.v b := by
    rcases order with ⟨l,k⟩|⟨l,k⟩
    · subst a; subst b; exact ⟨e,u.off⟩
    · subst a; subst b; exact ⟨G.sym e,u.off.2,u.off.1⟩
  obtain ⟨ab,na,nb⟩ := ends
  have sep : ∀ (P : Trace n) (c : V n), (∀ v, P.v v → u.cyc.v v) →
        ¬ u.cyc.v c → Apart P.v (point c).v := by
    intro P c inside no z hz eq
    change z = c at eq
    subst c
    exact no (inside z hz)
  have dis : Apart (point a).v (point b).v := by
    intro z t v
    have eq : a = b := Eq.trans (Eq.symm t) v
    rw [eq] at ab
    exact G.ir _ ab
  refine ⟨⟨X,r.z,F,T,a,a,b,b,r.P,r.Q,point a,point b,r.p,r.q,.one _,.one _,
    r.dis,sep _ _ r.insideP na,sep _ _ r.insideP nb,sep _ _ r.insideQ na,
    sep _ _ r.insideQ nb,dis,r.wrong,G.sym tx,ab,bx,?_⟩⟩
  intro g hg
  by_cases eq : g = u.edge
  · subst g
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl order))))))
  · exact Or.imp_right Or.inl (r.retained g hg eq)

def ColorData (u : Choice G M) (X F T : V n) (before after : Prop) :=
  (u.mixed = 2 ∧ ∃ i, (before ↔ 2*i < score u.cyc M) ∧
     (after ↔ 2*i < score u.cyc M)) ∨
  (before → ¬ after → Nonempty (WrongWay u X F T))

theorem stabilize {a b X F T : V n} {A B : Prop} (h : Hyp G M)
    (order : Same u.edge a b) (tx : G.adj a T) (bx : G.adj b X)
    (cd : ColorData u X F T A B) : Stable G M u.mixed (score u.cyc M) A B := by
  rcases cd with t|t
  · exact Or.inl t
  right
  intro z l
  obtain ⟨w⟩ := t z l
  exact wrong_ring h order tx bx w

/- Geometry still to be supplied for a pair of cuts. No cross edge is
   included among the fields. -/
structure PairOrder (r : Cut u f) (t : Cut u g) : Prop where
  red : u.pr.col.red g.1
  blue : u.pr.col.blue g.2
  after : ∀ v : Choice G M, v.cyc = r.newCycle → v.edge = f → Shortest v →
    ColorData u r.y f.2 g.1 (u.pr.col.red g.1) (v.pr.col.red g.1) ∧
    ColorData u r.x f.1 g.2 (u.pr.col.blue g.2) (v.pr.col.blue g.2) ∧
    (v.pr.col.red g.1 → v.pr.col.blue g.2 →
      ∃ t' : Cut v g, (t.x ≠ f.1 → t.x ≠ f.2 → t'.x = t.x) ∧
        (t.y ≠ f.1 → t.y ≠ f.2 → t'.y = t.y))

theorem cross (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (short : Shortest u) {r : Cut u f} {t : Cut u g}
    (order : PairOrder r t) : t.x ≠ f.1 → t.x ≠ f.2 → G.adj f.1 t.x := by
  obtain ⟨v,eq,ve,s⟩ := switched_choice h k mx bp short r
  obtain ⟨l,b,o⟩ := order.after v eq ve s
  obtain ⟨_,_,_,_,ax,byy,_⟩ := switch48 h short r
  obtain ⟨_,_,ag,bg,_⟩ := switch48 h short t
  have left := stabilize h (Or.inl ⟨rfl,rfl⟩) ag byy l
  have right := stabilize h (Or.inr ⟨rfl,rfl⟩) bg ax b
  exact (local49 h mx s ve t order.red order.blue left right o).1

structure TwoArcs (u : Choice G M) where
  f : Edge n
  g : Edge n
  r : Cut u f
  t : Cut u g
  fg : PairOrder r t
  gf : PairOrder t r
  y : V n
  alt : y = t.x ∨ y = u.edge.1
  P : Trace n
  Q : Trace n
  p : Path G.adj r.x f.1 P
  q : Path G.adj y g.1 Q
  lp : 3 ≤ P.size
  lq : 3 ≤ Q.size
  dis : Apart P.v Q.v
  ep : P.v f.2
  eq : Q.v g.2
  freeP : ∀ e ∈ M, ¬ Same e r.x f.1
  freeQ : ∀ e ∈ M, ¬ Same e y g.1
  cover : Covers M (close P r.x f.1) (close Q y g.1)

theorem make_splice (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (s : Shortest u) (A : TwoArcs u) : SpliceData G M := by
  have notQ : ∀ z, A.Q.v z → A.r.x ≠ z :=
    fun z hz e => A.dis z (e ▸ A.p.ends.1) hz
  have notP : ∀ z, A.P.v z → A.y ≠ z :=
    fun z hz e => A.dis z hz (e ▸ A.q.ends.1)
  have gx := cross h k mx bp s A.gf (notQ _ A.q.ends.2) (notQ _ A.eq)
  have fy : G.adj A.f.1 A.y := by
    rcases A.alt with t|t
    · have l := cross h k mx bp s A.fg
      rw [← t] at l
      exact l (notP _ A.p.ends.2) (notP _ A.ep)
    · rw [t]
      exact G.sym (switch48 h s A.r).2.2.1
  exact ⟨_,_,_,_,_,_,A.p,A.q,A.lp,A.lq,A.dis,fy,gx,A.freeP,A.freeQ,A.cover⟩

/- Alternative final configurations. Reorientation and switching the two
   colors are allowed by using a matching N representing M. -/
def ArcConstruction : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n}, Hyp G M → 3 ≤ M.length →
    Maximal G M → ∀ u : Choice G M, Optimal u → Connected (Minus G M) →
    MarkedLink G M u → Nonempty (Ring G M) ∨
    ∃ N : Matching n, Represents N M ∧ Hyp G N ∧ 3 ≤ N.length ∧ Maximal G N ∧
      ∃ v : Choice G N, Optimal v ∧ Nonempty (TwoArcs v)

theorem derive_exchange (bp : BridgeProfile) (arcs : ArcConstruction) : Exchange := by
  intro n G M h k mx u opt conn link
  rcases arcs h k mx u opt conn link with one|⟨N,rep,b,l,m,v,o,t⟩
  · obtain ⟨r⟩ := one
    exact Or.inl (ring_cycle r)
  · obtain ⟨a⟩ := t
    exact Or.inl (transfer rep (splice_data (make_splice b l m bp o.1 a)))

/- To use hopping one must first establish all four local properties
   for the concrete segment system, not just define an invariant. -/
def HopReady {n : Nat} (G : Graph n) (M : Matching n) (C : Trace n) :=
  ∀ (H : Hop.System n) (I : Hop.Inv n), Hop.Start G H I → Hop.LocalCut G H I →
    Hop.SymInv I → Hop.Finish G H I M C → ∀ a b,
    Hop.Reached H true a → Hop.Reached H false b → ¬ Hop.Bad H a b

theorem ready (best : Best G M C) : HopReady G M C := by
  intro H I i c s f a b p q
  exact Hop.hopping_of_local best i c s f p q

def RemainingReduction : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n}, Hyp G M →
    3 ≤ M.length → Maximal G M → Best G M C → HopReady G M C →
    score C M + 1 = M.length

theorem conditional_v2 (two : TwoEdgeCase) (kawa : Kawarabayashi)
    (remaining : RemainingReduction) (segments : Structure45)
    (comparison : Comparison46) (arcs : ArcConstruction) : LovaszWoodall := by
  have bp : BridgeProfile := derive_profile segments comparison
  intro n₀ G₀ M₀ h₀
  refine conditional_result two kawa ?_ bp (derive_exchange bp arcs) h₀
  intro n G M C h k mx b
  exact remaining h k mx b (ready b)

#check conditional_v2
#print axioms Hop.hopping_of_local
#print axioms derive_profile
#print axioms switch48
#print axioms local49
#print axioms make_splice
#print axioms conditional_v2
end LW
