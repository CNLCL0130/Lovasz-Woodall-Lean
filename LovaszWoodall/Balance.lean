import LovaszWoodall.Select
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {P Q : Trace n}
  {f g : Edge n} {u v : Choice G M} {a b x y : V n}

noncomputable section
open Classical
def ink (R : Region n) (x : V n) := if R x then 1 else 0
def mass (u : Choice G M) (f : Edge n) :=
  if f = u.edge then 1 else ink u.pr.col.red f.1 + ink u.pr.col.red f.2
end

/-- Each red segment contributes two ends, and the unique omitted edge
    contributes one. Needed only when comparing two shortest cycles. -/
def BalancedEnds (u : Choice G M) := (M.map (mass u)).sum = M.length

def Change (u : Choice G M) (g : Edge n) :=
  u.cyc.e g ∧ ((u.pr.col.red g.1 ∧ u.pr.col.blue g.2) ∨
    (u.pr.col.blue g.1 ∧ u.pr.col.red g.2))

theorem MixedAt.change (m : MixedAt u f) : Change u f := ⟨m.2.1,Or.inl m.2.2⟩

theorem strict_sum {α : Type} {F H : α → Nat} (L : List α)
    (le : ∀ i ∈ L, F i ≤ H i) :
    (L.map F).sum ≤ (L.map H).sum ∧
    ((L.map F).sum = (L.map H).sum → ∀ i ∈ L, F i = H i) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨d,e⟩ := ih (fun z h => le z (List.mem_cons_of_mem _ h))
    have l := le i (by simp)
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq z hz
    rcases List.mem_cons.mp hz with rfl|h
    · omega
    exact e (by omega) z h

open Classical
theorem score_mono {C D : Trace n} (m : ∀ i ∈ M, C.e i → D.e i) :
    score C M ≤ score D M ∧ (score C M = score D M → ∀ i ∈ M, D.e i → C.e i) := by
  induction M with
  | nil => simp [score]
  | cons i L ih =>
    obtain ⟨d,e⟩ := ih (fun z h => m z (List.mem_cons_of_mem _ h))
    have l := m i (by simp)
    rw [score,score]
    have cl : (if C.e i then 1 else 0) ≤ (if D.e i then 1 else 0) := by
      split <;> split <;> first | omega | contradiction | exact absurd (l (by assumption)) (by assumption)
    refine ⟨by omega,?_⟩
    intro eq z hz h
    rcases List.mem_cons.mp hz with rfl|t
    · apply Classical.byContradiction
      intro no
      rw [if_pos h,if_neg no] at eq
      omega
    exact e (by omega) z t h

theorem only_changes (h : Hyp G M) (small : u.mixed ≤ 2)
    (mf : f ∈ M) (mg : g ∈ M) (ne : g ≠ f)
    (cf : Change u f) (cg : Change u g) :
    ∀ i ∈ M, Change u i → i=f ∨ i=g := by
  let C := {u.cyc with e := fun i => i=f ∨ i=g}
  let D := {u.cyc with e := Change u}
  have eq : score C M = 2 := exactly_two ne.symm C (matching_nd h.mat) mf mg (fun _ _ => Iff.rfl)
  have le : score D M ≤ 2 := small
  have sub : ∀ i ∈ M, C.e i → D.e i := by
    intro i mi hi
    rcases (show i=f ∨ i=g from hi) with rfl|rfl <;> assumption
  obtain ⟨l,e⟩ := score_mono sub
  exact e (by omega)

theorem constant_on (u : Choice G M) (p : Path G.adj a b P)
    (es : ∀ i, P.e i → u.cyc.e i) (vs : ∀ z, P.v z → u.cyc.v z)
    (none : ∀ i ∈ M, P.e i → ¬Change u i) :
    ∀ z, P.v z → (u.pr.col.blue a ↔ u.pr.col.blue z) := by
  induction p with
  | one => intro z h; rw [show z=_ from h]
  | @join a b c d U W l r e dis i j =>
    have left := i (fun _ h => es _ (Or.inl h)) (fun _ h => vs _ (Or.inl h))
      (fun _ m h => none _ m (Or.inl h))
    have right := j (fun _ h => es _ (Or.inr (Or.inl h))) (fun _ h => vs _ (Or.inr h))
      (fun _ m h => none _ m (Or.inr (Or.inl h)))
    have bc : u.cyc.e (b,c) := es _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have same : u.pr.col.blue b ↔ u.pr.col.blue c := by
      by_cases fr : Free M b c
      · exact ⟨fun h => blue_step u h bc fr,fun h => blue_step u h (reverse_cycle u.best.1 bc)
          (fun i m t => fr i m (flip.mp t))⟩
      have mem : ∃ i ∈ M, Same i b c := by
        apply Classical.byContradiction
        exact fun no => fr (fun i m t => no ⟨i,m,t⟩)
      obtain ⟨z,m,t⟩ := mem
      have no := none z m (Or.inr (Or.inr t))
      have ez := es _ (Or.inr (Or.inr t))
      have rb := (u.pr.col.part _).mp (vs b (Or.inl l.ends.2))
      have rc := (u.pr.col.part _).mp (vs c (Or.inr r.ends.1))
      constructor
      · intro hb
        apply Classical.byContradiction
        intro nc
        have hc := rc.resolve_right nc
        apply no; refine ⟨ez,?_⟩
        rcases t with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t]
        · exact Or.inr ⟨hb,hc⟩
        exact Or.inl ⟨hc,hb⟩
      · intro hc
        apply Classical.byContradiction
        intro nb
        have hb := rb.resolve_right nb
        apply no; refine ⟨ez,?_⟩
        rcases t with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t]
        · exact Or.inl ⟨hb,hc⟩
        exact Or.inr ⟨hc,hb⟩
    intro z hz
    exact Or.elim hz (left z) (fun h => ((left b l.ends.2).trans same).trans (right z h))

theorem mass_one (m : MixedAt u f) : mass u f = 1 := by
  have no := u.pr.col.apart f.2
  have nr : ¬u.pr.col.red f.2 := fun r => no r m.2.2.2
  simp [mass,ink,m.2.2.1,nr]

theorem mass_order (u v : Choice G M) (i : Edge n)
    (no : i ≠ u.edge) (no' : i ≠ v.edge)
    (le : ∀ z, z=i.1 ∨ z=i.2 → u.pr.col.red z → v.pr.col.red z) :
    mass u i ≤ mass v i := by
  have step : ∀ z, z=i.1 ∨ z=i.2 → ink u.pr.col.red z ≤ ink v.pr.col.red z := by
    intro z t
    by_cases r : u.pr.col.red z
    · simp [ink,r,le z t r]
    simp [ink,r]
  rw [mass,mass,if_neg no,if_neg no']
  exact Nat.add_le_add (step _ (Or.inl rfl)) (step _ (Or.inr rfl))

theorem mass_rigid (bu : BalancedEnds u) (bv : BalancedEnds v)
    (mv : MixedAt u v.edge) (mu : MixedAt v u.edge)
    (mg : MixedAt u g) (ne : g ≠ v.edge)
    (comp : (∀ i ∈ M, i ≠ u.edge → i ≠ v.edge → mass u i ≤ mass v i) ∨
      (∀ i ∈ M, i ≠ u.edge → i ≠ v.edge → mass v i ≤ mass u i))
    (one : v.pr.col.red g.1 ∨ v.pr.col.blue g.2) :
    v.pr.col.red g.1 ∧ v.pr.col.blue g.2 := by
  have e1 : mass u u.edge = mass v u.edge := by rw [mass_one mu]; simp [mass]
  have e2 : mass u v.edge = mass v v.edge := by rw [mass_one mv]; simp [mass]
  have eq : (M.map (mass u)).sum = (M.map (mass v)).sum := bu.trans bv.symm
  have me : mass u g = mass v g := by
    rcases comp with l|l
    · apply (strict_sum (F:=mass u) (H:=mass v) M _).2 eq g mg.1
      intro i mi
      by_cases a : i=u.edge
      · subst i; exact Nat.le_of_eq e1
      by_cases b : i=v.edge
      · subst i; exact Nat.le_of_eq e2
      exact l _ mi a b
    · symm
      apply (strict_sum (F:=mass v) (H:=mass u) M _).2 eq.symm g mg.1
      intro i mi
      by_cases a : i=u.edge
      · subst i; exact Nat.le_of_eq e1.symm
      by_cases b : i=v.edge
      · subst i; exact Nat.le_of_eq e2.symm
      exact l _ mi a b
  rw [mass_one mg,mass,if_neg ne] at me
  rcases one with r|b
  · refine ⟨r,?_⟩
    apply ((v.pr.col.part _).mp (v.best.1.inc (v.rest _ mg.1 ne)).2).resolve_left
    intro r2
    simp [ink,r,r2] at me
  · refine ⟨?_,b⟩
    have no : ¬v.pr.col.red g.2 := fun h => v.pr.col.apart _ h b
    exact Classical.byContradiction fun n => by simp [ink,no,n] at me

theorem two_preserve (h : Hyp G M) (opt : Optimal u) (bu : BalancedEnds u)
    (bv : BalancedEnds v) (d : u.mixed = 2) (mf : MixedAt u f) (mg : MixedAt u g)
    (ne : g ≠ f) {r : Cut u f} (hr : ExactCut r)
    (eq : v.cyc = r.newCycle) (ve : v.edge = f) (sv : Shortest v)
    (opp : ¬Parallel r g) : v.pr.col.red g.1 ∧ v.pr.col.blue g.2 := by
  obtain ⟨sx,ty,af,bf,_⟩ := switch48 h opt.1 r
  have e : v.cyc.e u.edge := by rw [eq]; exact Or.inl (Or.inr
    (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  have mu : MixedAt v u.edge := ⟨u.inside,e,
    v.pr.redNeighbors _ (v.best.1.inc e).1 (by rw [ve]; exact G.sym af),
    v.pr.blueNeighbors _ (v.best.1.inc e).2 (by rw [ve]; exact G.sym bf)⟩
  have vm : ∀ i, r.P.e i → v.cyc.e i := by
    rw [eq]; exact fun _ t => Or.inl (Or.inl t)
  have vs : ∀ i, r.P.v i → v.cyc.v i := by
    rw [eq]; exact fun _ t => Or.inl t
  have noU : ¬r.P.v u.edge.1 := fun z => u.off.1 (r.part _ z)
  have nf := r.excludes.1
  have us := r.part
  have ue := hr.2.2.2.2.2.2
  have gr := r.kept g mg.1 ne (fun t => u.missed (t ▸ mg.2.1))
  have redS : v.pr.col.red r.s := v.pr.redNeighbors _ (vs _ r.path.ends.2)
    (by rw [ve,sx]; exact cy_adj u.best.1 hr.1)
  have blueT : v.pr.col.blue r.t := v.pr.blueNeighbors _ (vs _ r.path.ends.1)
    (by rw [ve,ty]; exact cy_adj u.best.1 hr.2.1)
  have cut : ∃ U W, Path G.adj r.t g.2 U ∧ Path G.adj g.1 r.s W ∧
      Apart U.v W.v ∧ r.P = glue U W g.2 g.1 := by
    obtain ⟨i,j,U,W,o,p,q,sep,sp⟩ := splitEdge r.path gr
    rcases o with ⟨l,k⟩|⟨l,k⟩ <;> subst i <;> subst j
    · exact (opp ⟨_,_,p,q,sep,sp⟩).elim
    exact ⟨_,_,p,q,sep,sp⟩
  obtain ⟨U,W,p,q,sep,sp⟩ := cut
  have inL : ∀ i, U.v i → r.P.v i := by rw [sp]; exact fun _ t => Or.inl t
  have inR : ∀ i, W.v i → r.P.v i := by rw [sp]; exact fun _ t => Or.inr t
  have eL : ∀ i, U.e i → r.P.e i := by rw [sp]; exact fun _ t => Or.inl t
  have eR : ∀ i, W.e i → r.P.e i := by rw [sp]; exact fun _ t => Or.inr (Or.inl t)
  have only := only_changes h (Nat.le_of_eq d) mf.1 mg.1 ne mf.change mg.change
  have oldL := constant_on u (reversePath p) (fun i z => ue _ (eL _ z))
    (fun i z => us _ (inL _ z)) (by
      intro i mi hit c
      rcases only i mi c with a|a <;> subst i
      · exact nf (inL _ (p.inc hit).1)
      exact sep _ (p.inc hit).1 q.ends.1)
  have oldR := constant_on u q (fun i z => ue _ (eR _ z))
    (fun i z => us _ (inR _ z)) (by
      intro i mi hit c
      rcases only i mi c with a|a <;> subst i
      · exact nf (inR _ (q.inc hit).1)
      exact sep _ p.ends.2 (q.inc hit).2)
  have either : (∀ i ∈ M, U.e i → ¬ Change v i) ∨ (∀ i ∈ M, W.e i → ¬ Change v i) := by
    by_cases has : ∃ i ∈ M, U.e i ∧ Change v i
    · obtain ⟨i,mi,hi,ci⟩ := has
      have ni : i ≠ u.edge := by intro e; subst i; exact noU (inL _ (p.inc hi).1)
      have uniq := only_changes h (Nat.le_trans (opt.2 v sv) (Nat.le_of_eq d))
        u.inside mi ni mu.change ci
      right
      intro j mj hj cj
      rcases uniq j mj cj with a|a <;> subst j
      · exact noU (inR _ (q.inc hj).1)
      exact sep _ (p.inc hi).1 (q.inc hj).1
    exact Or.inl (fun i mi hi ci => has ⟨i,mi,hi,ci⟩)
  have mem : ∀ i ∈ M, i ≠ u.edge → i ≠ v.edge →
      ∀ z, z=i.1 ∨ z=i.2 → U.v z ∨ W.v z := by
    intro i mi no nf z hz
    have m := r.path.inc (r.kept _ mi (by rw [ve] at nf; exact nf) no)
    rw [sp] at m
    rcases hz with rfl|rfl
    · exact m.1
    exact m.2
  apply mass_rigid bu bv (by rw [ve]; exact mf) mu mg (by rw [ve]; exact ne)
  · rcases either with l|l
    · have same := constant_on v p (fun i z => vm _ (eL _ z)) (fun i z => vs _ (inL _ z)) l
      right
      intro i mi nu nv
      apply mass_order _ _ _ nv nu
      intro z hz red
      rcases mem i mi nu nv z hz with a|a
      · exact (v.pr.col.apart _ red ((same z a).mp blueT)).elim
      exact ((u.pr.col.part _).mp (us _ (inR _ a))).resolve_right
        (fun b => u.pr.col.apart _ mg.2.2.1 ((oldR z a).mpr b))
    · have same := constant_on v (reversePath q) (fun i z => vm _ (eR _ z))
        (fun i z => vs _ (inR _ z)) l
      left
      intro i mi nu nv
      apply mass_order _ _ _ nu nv
      intro z hz red
      rcases mem i mi nu nv z hz with a|a
      · exact (u.pr.col.apart _ red ((oldL z a).mp mg.2.2.2)).elim
      exact ((v.pr.col.part _).mp (vs _ (inR _ a))).resolve_right
        (fun b => v.pr.col.apart _ redS ((same z a).mpr b))
  · rcases either with l|l
    · have same := constant_on v p (fun i z => vm _ (eL _ z)) (fun i z => vs _ (inL _ z)) l
      exact Or.inr ((same _ p.ends.2).mp blueT)
    · have same := constant_on v (reversePath q) (fun i z => vm _ (eR _ z))
        (fun i z => vs _ (inR _ z)) l
      exact Or.inl (((v.pr.col.part _).mp (vs _ (inR _ q.ends.1))).resolve_right
        (fun b => v.pr.col.apart _ redS ((same _ q.ends.1).mpr b)))
end LW
