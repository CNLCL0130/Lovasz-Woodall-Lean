import LovaszWoodall.Normalize
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C D : Trace n}
  {f g : Edge n} {u : Choice G M} {a b x y : V n}

def NeighbourCross (G : Graph n) (C : Trace n) (f g : Edge n) (c : V n) :=
  ∀ z, z ≠ g.2 → z ≠ f.1 → z ≠ f.2 → C.e (g.1,z) ∨ z=c → G.adj f.1 z

theorem both_cross (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (opt : Optimal u) (mf : MixedAt u f) (mg : MixedAt u g)
    (ne : g ≠ f) (order : ∀ r : Cut u f, ExactCut r → Arrangement r g) :
    NeighbourCross G u.cyc f g u.edge.1 ∧
    NeighbourCross G u.cyc f.swap g.swap u.edge.2 := by
  obtain ⟨t,ht,af,bf,l,r⟩ := lemma49 h k mx bp opt mf mg ne order
  constructor
  · intro z nz i j e
    rcases e with e|e
    · have eq := only_other u.best.1 (show u.cyc.e (g.1,g.2) from mg.2.1) e ht.1 nz ht.2.2.1
      subst z; exact l i j
    subst z; exact af
  · intro z nz i j e
    rcases e with e|e
    · have eq := only_other u.best.1 (reverse_cycle u.best.1 (show u.cyc.e (g.1,g.2) from mg.2.1))
        e ht.2.1 nz ht.2.2.2.1
      subst z; exact r j i
    subst z; exact bf

theorem splice_neighbours (cy : Cycle G.adj C) (dy : Cycle G.adj D)
    (sep : Apart C.v D.v) (cov : Covers M C D)
    (cf : C.e f) (dg : D.e g)
    (lf : ∀ z, z ≠ f.2 → Free M z f.1) (rg : ∀ z, z ≠ g.2 → Free M z g.1)
    (one : ∀ z, C.e (f.1,z) → z ≠ f.2 → z ≠ g.1 → z ≠ g.2 → G.adj g.1 z)
    (two : ∀ z, D.e (g.1,z) → z ≠ g.2 → z ≠ f.1 → z ≠ f.2 → G.adj f.1 z) :
    Goal G M := by
  obtain ⟨i,hi,ni⟩ := other_incident cy cf
  obtain ⟨j,hj,nj⟩ := other_incident dy dg
  have vi : C.v i := (cy.inc hi).2
  have vj : D.v j := (dy.inc hj).2
  have gx := one i hi ni (fun e => sep _ (e ▸ vi) (dy.inc dg).1)
    (fun e => sep _ (e ▸ vi) (dy.inc dg).2)
  have fy := two j hj nj (fun e => sep _ (cy.inc cf).1 (e ▸ vj))
    (fun e => sep _ (cy.inc cf).2 (e ▸ vj))
  obtain ⟨P,p,lp,_,cp⟩ := open_other cy cf hi
  obtain ⟨Q,q,lq,_,dq⟩ := open_other dy dg hj
  rw [cp,dq] at sep cov
  exact splice p q lp lq sep fy gx (lf _ ni) (rg _ nj) cov

theorem free_flip (h : Hyp G M) (mf : f ∈ M) (z : V n) (ne : z ≠ f.1) :
    Free M z f.2 := by
  intro e me o
  by_cases ef : e = f
  · subst e
    rcases o with ⟨l,_⟩|⟨l,_⟩
    · exact ne l.symm
    have ed := h.mat.1 _ mf
    exact G.ir _ (l ▸ ed : G.adj f.2 f.2)
  obtain ⟨_,a,_,b⟩ := disjoint_matching h.mat mf me ef
  exact o.elim (fun z => b z.2) (fun z => a z.1)

theorem splice_selected (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (opt : Optimal u) (S : SplitResult u a b x y)
    (ra : u.pr.col.red a) (rb : u.pr.col.red b)
    (bx : u.pr.col.blue x) (by' : u.pr.col.blue y) (nx : ¬u.cyc.e (a,x))
    (mf : MixedAt u f) (mg : MixedAt u g) (lf : S.arcs.L.e f) (rg : S.arcs.R.e g)
    (fg : ∀ r : Cut u f, ExactCut r → Arrangement r g)
    (gf : ∀ t : Cut u g, ExactCut t → Arrangement t f) : Goal G M := by
  have cf := S.left f lf
  have dg := S.right g rg
  have ne : g ≠ f := by
    intro eq; subst g
    exact S.dis _ (S.cy.inc cf).1 (S.dy.inc dg).1
  obtain ⟨l,r⟩ := both_cross h k mx bp opt mf mg ne fg
  obtain ⟨l',r'⟩ := both_cross h k mx bp opt mg mf ne.symm gf
  by_cases hfa : f.1 = a
  · have fx : f.2 ≠ x := by
      intro e
      exact nx (Eq.mp (congrArg u.cyc.e (show f = (a,x) from Prod.ext hfa e)) mf.2.1)
    have fa : f.2 ≠ a := fun e => u.pr.col.apart _ ra (e ▸ mf.2.2.2)
    have gb : g.2 ≠ b := fun e => u.pr.col.apart _ rb (e ▸ mg.2.2.2)
    apply splice_neighbours (f := f.swap) (g := g.swap) S.cy S.dy S.dis S.cov
      (reverse_cycle S.cy (show S.C.e (f.1,f.2) from cf))
      (reverse_cycle S.dy (show S.D.e (g.1,g.2) from dg))
      (free_flip h mf.1) (free_flip h mg.1)
    · intro z e n i j
      exact r' _ n i j (Or.inl (S.oldL _ _ e (u.best.1.inc mf.2.1).2 fa fx))
    · intro z e n i j
      apply r _ n i j
      rcases S.oldR _ _ e (u.best.1.inc mg.2.1).2 with t|t|t
      · exact Or.inl t
      · exact (gb t.1).elim
      · exact Or.inr t.2
  · have fx : f.1 ≠ x := fun e => u.pr.col.apart _ (e ▸ mf.2.2.1) bx
    have gy : g.1 ≠ y := fun e => u.pr.col.apart _ (e ▸ mg.2.2.1) by'
    apply splice_neighbours S.cy S.dy S.dis S.cov cf dg
      (fun _ => incident_free h mf.1) (fun _ => incident_free h mg.1)
    · intro z e n i j
      exact l' _ n i j (Or.inl (S.oldL _ _ e (u.best.1.inc mf.2.1).1 hfa fx))
    · intro z e n i j
      apply l _ n i j
      rcases S.oldR _ _ e (u.best.1.inc mg.2.1).1 with t|t|t
      · exact Or.inl t
      · exact Or.inr t.2
      · exact (gy t.1).elim
end LW
