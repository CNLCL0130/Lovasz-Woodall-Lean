import LovaszWoodall.Extract
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q : Trace n} {f g : Edge n}
  {u v : Choice G M} {a b x y : V n}

def ExactCut (D : Cut u f) :=
  u.cyc.e (f.1,D.x) ∧ u.cyc.e (f.2,D.y) ∧ D.x ≠ f.2 ∧ D.y ≠ f.1 ∧
  (∀ z, u.cyc.v z → z ≠ f.1 → z ≠ f.2 → D.P.v z) ∧
  (∀ i j, u.cyc.e (i,j) → i ≠ f.1 → j ≠ f.1 → i ≠ f.2 → j ≠ f.2 → D.P.e (i,j)) ∧ (∀ i, D.P.e i → u.cyc.e i)

def MixedAt (u : Choice G M) (f : Edge n) :=
  f ∈ M ∧ u.cyc.e f ∧ u.pr.col.red f.1 ∧ u.pr.col.blue f.2

theorem lemma48 (h : Hyp G M) (k : 3 ≤ M.length) (s : Shortest u)
    (m : MixedAt u f) :
    ∃ D : Cut u f, ExactCut D ∧ G.adj u.edge.1 f.1 ∧ G.adj u.edge.2 f.2 ∧
    G.adj u.edge.1 D.x ∧ G.adj u.edge.2 D.y ∧ Cycle G.adj D.newCycle ∧
    Good M D.newCycle ∧ ¬ D.newCycle.e f ∧ score D.newCycle M + 1 = M.length ∧
    D.newCycle.size = u.cyc.size ∧
    ∀ E, Cycle G.adj E → Good M E → score E M + 1 = M.length → D.newCycle.size ≤ E.size := by
  obtain ⟨D,d⟩ := extract_cut h k s m.1 m.2.1 m.2.2.1 m.2.2.2
  obtain ⟨_,_,af,bf,ax,by',sz,mi⟩ := switch48 h s D
  obtain ⟨cy,gd,one,no,_⟩ := D.swap h
  exact ⟨D,d,af,bf,ax,by',cy,gd,no,one,sz,mi⟩

theorem only_other (cy : Cycle G.adj C) (ab : C.e (a,b))
    (ax : C.e (a,x)) (ay : C.e (a,y)) (nx : x ≠ b) (ny : y ≠ b) : x = y := by
  obtain ⟨T,t,eq⟩ := openEdge cy ab
  rw [eq] at ax ay
  exact path_unique t (Or.resolve_right ax (fun o =>
    o.elim (fun h => nx h.2) (fun h => nx (h.2.trans h.1))))
    (Or.resolve_right ay (fun o =>
    o.elim (fun h => ny h.2) (fun h => ny (h.2.trans h.1))))

theorem reverse_cycle (cy : Cycle G.adj C) (hit : C.e (x,y)) : C.e (y,x) := by
  obtain ⟨T,t,eq⟩ := openEdge cy hit
  rw [eq]; exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem disjoint_matching (h : IsMatching G M) (mf : f ∈ M) (mg : g ∈ M)
    (ne : g ≠ f) : g.1 ≠ f.1 ∧ g.1 ≠ f.2 ∧ g.2 ≠ f.1 ∧ g.2 ≠ f.2 := by
  induction M with
  | nil => simp at mf
  | cons e L ih =>
    obtain ⟨d,r⟩ := List.pairwise_cons.mp h.2
    rcases List.mem_cons.mp mf with rfl|l <;> rcases List.mem_cons.mp mg with rfl|t
    · exact (ne rfl).elim
    · obtain ⟨i,j,k,m⟩ := d g t
      exact ⟨i.symm,k.symm,j.symm,m.symm⟩
    · exact d f l
    · exact ih ⟨fun i hi => h.1 i (List.mem_cons_of_mem _ hi),r⟩ l t

theorem survives (h : Hyp G M) (k : 3 ≤ M.length) (s : Shortest v)
    {r : Cut u f} {t : Cut u g} (hr : ExactCut r) (ht : ExactCut t)
    (eq : v.cyc = r.newCycle) (_ve : v.edge = f) (ne : g ≠ f)
    (red : v.pr.col.red g.1) (blue : v.pr.col.blue g.2) :
    ∃ t' : Cut v g, (t.x ≠ f.1 → t.x ≠ f.2 → t'.x = t.x) ∧
      (t.y ≠ f.1 → t.y ≠ f.2 → t'.y = t.y) := by
  have seen : v.cyc.e g := by
    rw [eq]
    exact Or.inl (Or.inl (r.kept _ t.inc ne (fun e => u.missed (e ▸ t.seen))))
  obtain ⟨w,l,j,nx,ny,_⟩ := extract_cut h k s t.inc seen red blue
  obtain ⟨a,b,c,d⟩ := disjoint_matching h.mat r.inc t.inc ne
  have keep := hr.2.2.2.2.2.1
  refine ⟨w,?_,?_⟩
  · intro i j'
    apply only_other v.best.1 (show v.cyc.e (g.1,g.2) from seen) l _ nx ht.2.2.1
    rw [eq]; exact Or.inl (Or.inl (keep _ _ ht.1 a i b j'))
  · intro i j'
    apply only_other v.best.1 (reverse_cycle v.best.1 (show v.cyc.e (g.1,g.2) from seen))
      j _ ny ht.2.2.2.1
    rw [eq]; exact Or.inl (Or.inl (keep _ _ ht.2.1 c i d j'))

/-- A connection outside the exchanged cycle cannot bypass the omitted edge. -/
theorem nonconsecutive (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (s : Shortest u) (m : MixedAt u f)
    (p : Path (Minus G M) f.1 f.2 P)
    (inter : ∀ z, P.v z → u.cyc.v z → z = f.1 ∨ z = f.2)
    (off : ¬P.v u.edge.1 ∧ ¬P.v u.edge.2) : False := by
  obtain ⟨r,_⟩ := lemma48 h k s m
  obtain ⟨v,eq,ve,_⟩ := switched_choice h k mx bp s r
  have q : Path (Minus G [v.edge]) v.edge.1 v.edge.2 P := by
    rw [ve]
    exact p.mono (fun a b t => ⟨t.1,fun e he => by
      simp at he; subst e; exact t.2 f m.1⟩)
  apply v.pr.bridge P q
  rw [eq]
  intro z hz hv
  rcases (show r.P.v z ∨ z = u.edge.1 ∨ z = u.edge.2 from hv) with l|l|l
  · rcases inter z hz (r.part z l) with e|e
    · exact r.excludes.1 (e ▸ l)
    exact r.excludes.2 (e ▸ l)
  · exact off.1 (l ▸ hz)
  · exact off.2 (l ▸ hz)
end LW
