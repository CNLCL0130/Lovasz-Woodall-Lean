import LovaszWoodall.Complement
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C D : Trace n}
  {f g : Edge n} {u : Choice G M} {x y : V n}

theorem other_incident (cy : Cycle G.adj C) (hit : C.e f) :
    ∃ z, C.e (f.1,z) ∧ z ≠ f.2 := by
  obtain ⟨T,t,eq⟩ := openEdge cy hit
  have sz : 3 ≤ T.size := by
    have hs : 3 ≤ C.size := by
      obtain ⟨_,_,_,_,_,le,rfl⟩ := cy
      exact le
    rw [eq] at hs; exact hs
  rcases peel t with ⟨_,rfl⟩|⟨z,Q,q,_,_,rfl⟩
  · exact (by simp [point] at sz)
  refine ⟨z,by rw [eq]; exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),?_⟩
  intro e
  rcases peel q with ⟨_,rfl⟩|⟨w,W,p,_,no,_⟩
  · simp [glue,point] at sz
  exact no (e.symm ▸ p.ends.2)

theorem incident_free (h : Hyp G M) (mf : f ∈ M) (ne : x ≠ f.2) : Free M x f.1 := by
  intro e me o
  by_cases ef : e = f
  · subst e
    rcases o with ⟨l,r⟩|⟨_,r⟩
    · have ed := h.mat.1 _ mf
      exact G.ir _ (r ▸ ed : G.adj f.1 f.1)
    · exact ne r.symm
  obtain ⟨a,_,b,_⟩ := disjoint_matching h.mat mf me ef
  exact o.elim (fun z => b z.2) (fun z => a z.1)

theorem open_other (cy : Cycle G.adj C) (m : C.e f) (e : C.e (f.1,x)) :
    ∃ P, Path G.adj x f.1 P ∧ 3 ≤ P.size ∧ P.v f.2 ∧ C = close P x f.1 := by
  obtain ⟨P,p,eq⟩ := openEdge cy (reverse_cycle cy e)
  have z := (cy.inc m).2
  have len : 3 ≤ C.size := by
    obtain ⟨_,_,_,_,_,le,rfl⟩ := cy
    exact le
  rw [eq] at z len
  exact ⟨_,p,len,z,eq⟩

/-- Information about the two cycles before the final splice.
    No cut, cross edge, path length or switched color is supplied. -/
structure PairCycles (u : Choice G M) where
  C : Trace n
  D : Trace n
  left : Cycle G.adj C
  right : Cycle G.adj D
  dis : Apart C.v D.v
  cov : Covers M C D
  f : Edge n
  g : Edge n
  mf : MixedAt u f
  mg : MixedAt u g
  cf : C.e f
  dg : D.e g
  oldL : ∀ z, C.e (f.1,z) → z ≠ f.2 → u.cyc.e (f.1,z)
  oldR : ∀ z, D.e (g.1,z) → z ≠ g.2 → u.cyc.e (g.1,z) ∨ z = u.edge.1
  fg : ∀ r : Cut u f, ExactCut r → Arrangement r g
  gf : ∀ t : Cut u g, ExactCut t → Arrangement t f

theorem pair_to_arcs (h : Hyp G M) (k : 3 ≤ M.length)
    (o : Optimal u) (A : PairCycles u) : Nonempty (TwoArcs u) := by
  obtain ⟨r,hr,_⟩ := lemma48 h k o.1 A.mf
  obtain ⟨t,ht,_⟩ := lemma48 h k o.1 A.mg
  have ne : A.g ≠ A.f := by
    intro eq
    exact A.dis _ (A.left.inc A.cf).1 (A.right.inc (eq ▸ A.dg : A.D.e A.f)).1
  have fg := derive_order h k o hr ht A.mg ne (A.fg r hr)
  have gf := derive_order h k o ht hr A.mf ne.symm (A.gf t ht)
  obtain ⟨x,ex,nx⟩ := other_incident A.left A.cf
  obtain ⟨y,ey,ny⟩ := other_incident A.right A.dg
  have xx := only_other u.best.1 (show u.cyc.e (A.f.1,A.f.2) from A.mf.2.1)
    (A.oldL x ex nx) hr.1 nx hr.2.2.1
  subst x
  have alt : y=t.x ∨ y=u.edge.1 := by
    rcases A.oldR y ey ny with l|l
    · exact Or.inl (only_other u.best.1 (show u.cyc.e (A.g.1,A.g.2) from A.mg.2.1)
        l ht.1 ny ht.2.2.1)
    exact Or.inr l
  obtain ⟨P,p,lp,pf,cp⟩ := open_other A.left A.cf ex
  obtain ⟨Q,q,lq,qg,dq⟩ := open_other A.right A.dg ey
  have dis := A.dis
  have cov := A.cov
  rw [cp,dq] at dis cov
  exact ⟨⟨_,_,r,t,fg,gf,y,alt,P,Q,p,q,lp,lq,dis,pf,qg,
    incident_free h A.mf.1 nx,incident_free h A.mg.1 ny,cov⟩⟩

theorem join_pair (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (o : Optimal u) (A : PairCycles u) : Goal G M := by
  obtain ⟨ar⟩ := pair_to_arcs h k o A
  exact splice_data (make_splice h k mx bp o.1 ar)
end LW
