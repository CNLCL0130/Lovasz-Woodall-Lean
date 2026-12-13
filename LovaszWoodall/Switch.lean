import LovaszWoodall.Segments
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n}
  {u : Choice G M}

theorem one_missing_score (nd : M.Nodup) (m : f ∈ M) (miss : ¬ C.e f)
    (all : ∀ g ∈ M, g ≠ f → C.e g) : score C M + 1 = M.length := by
  induction M with
  | nil => simp at m
  | cons x xs ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    rw [score,List.length_cons]
    by_cases h : x = f
    · subst x
      have h : Through xs C := by
        intro g hg
        exact all g (by simp [hg]) (fun e => no (e ▸ hg))
      rw [if_neg miss,full_iff.mpr h]
      omega
    · have t := ih d ((List.mem_cons.mp m).resolve_left (Ne.symm h))
        (fun g hg => all g (List.mem_cons_of_mem _ hg))
      rw [if_pos (all x (by simp) h)]
      omega

theorem matching_nd (h : IsMatching G M) : M.Nodup :=
  h.2.imp (by intro a b t e; subst b; exact t.1 rfl)

theorem Choice.off (u : Choice G M) : ¬ u.cyc.v u.edge.1 ∧ ¬ u.cyc.v u.edge.2 :=
  (u.best.2.1 _ u.inside).resolve_left u.missed

/- Input from cutting C at the first/last attachments around f.
   P runs from t to s. Distances count excess vertices on the two tails.
   The conclusions at distance zero encode the meaning of those coordinates. -/
/- Coordinates are measured outwards from the matched endpoint.
   A second attachment is strictly closer to the endpoint. -/
structure Tail (G : Graph n) (a f x s : V n) (excess : Nat) where
  atPos : Nat → V n
  zero : atPos 0 = f
  one : atPos 1 = x
  last : atPos (excess+1) = s
  second : ∃ i, i < excess+1 ∧ G.adj a (atPos i)

theorem tail_tight {a b x s : V n} {k : Nat} (r : Tail G a b x s k) (h : k = 0) :
    s = x ∧ G.adj a b := by
  subst k
  obtain ⟨i,lt,adj⟩ := r.second
  have z : i = 0 := by omega
  rw [z,r.zero] at adj
  exact ⟨r.last.symm.trans r.one,adj⟩

structure Cut (u : Choice G M) (f : Edge n) where
  s : V n
  t : V n
  P : Trace n
  left : Nat
  right : Nat
  path : Path G.adj t s P
  part : ∀ v, P.v v → u.cyc.v v
  size : u.cyc.size = P.size + 2 + left + right
  inc : f ∈ M
  seen : u.cyc.e f
  excludes : ¬ P.v f.1 ∧ ¬ P.v f.2
  kept : ∀ g ∈ M, g ≠ f → g ≠ u.edge → P.e g
  se : G.adj s u.edge.1
  et : G.adj u.edge.2 t
  x : V n
  y : V n
  tailL : Tail G u.edge.1 f.1 x s left
  tailR : Tail G u.edge.2 f.2 y t right

def Cut.newCycle (r : Cut u f) : Trace n :=
  close (glue r.P (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2)
    r.s u.edge.1) r.t u.edge.2

theorem Cut.swap (r : Cut u f) (h : Hyp G M) :
    Cycle G.adj r.newCycle ∧ Good M r.newCycle ∧
    score r.newCycle M + 1 = M.length ∧ ¬ r.newCycle.e f ∧
    r.newCycle.size = r.P.size + 2 := by
  have e := h.mat.1 u.edge u.inside
  have sep : Apart (point u.edge.1).v (point u.edge.2).v := by
    intro z a b
    have eq : u.edge.1 = u.edge.2 := Eq.trans (Eq.symm a) b
    rw [eq] at e
    exact G.ir _ e
  have q := (Path.one _).join (.one _) e sep
  have dis : Apart r.P.v (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2).v := by
    intro z hz t
    change z = u.edge.1 ∨ z = u.edge.2 at t
    rcases t with eq|eq
    · exact u.off.1 (eq ▸ r.part z hz)
    · exact u.off.2 (eq ▸ r.part z hz)
  have cy : Cycle G.adj r.newCycle := by
    exact ⟨_,_,_,r.path.join q r.se dis,r.et,by
      have := r.path.size_pos
      simp only [glue,point]; omega,rfl⟩
  have outside : ∀ z, u.cyc.v z → ¬ r.P.v z → ¬ r.newCycle.v z := by
    intro z hz hp t
    change r.P.v z ∨ z = u.edge.1 ∨ z = u.edge.2 at t
    rcases t with w|w|w
    · exact hp w
    · exact u.off.1 (w ▸ hz)
    · exact u.off.2 (w ▸ hz)
  have old := u.best.1.inc r.seen
  have off := And.intro (outside _ old.1 r.excludes.1) (outside _ old.2 r.excludes.2)
  have miss : ¬ r.newCycle.e f := fun he => off.1 (cy.inc he).1
  have keep : ∀ g ∈ M, g ≠ f → r.newCycle.e g := by
    intro g hg ne
    by_cases eq : g = u.edge
    · subst g
      exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inl (Or.inl (r.kept g hg ne eq))
  have good : Good M r.newCycle := by
    intro g hg
    by_cases eq : g = f
    · subst g; exact Or.inr off
    · exact Or.inl (keep g hg eq)
  exact ⟨cy,good,one_missing_score (matching_nd h.mat) r.inc miss keep,miss,rfl⟩

theorem switch48 (h : Hyp G M) (short : Shortest u) (r : Cut u f) :
    r.s = r.x ∧ r.t = r.y ∧ G.adj u.edge.1 f.1 ∧ G.adj u.edge.2 f.2 ∧
    G.adj u.edge.1 r.x ∧ G.adj u.edge.2 r.y ∧ r.newCycle.size = u.cyc.size ∧
    ∀ D, Cycle G.adj D → Good M D → score D M + 1 = M.length →
      r.newCycle.size ≤ D.size := by
  obtain ⟨cy,g,k,_,l⟩ := r.swap h
  have m := short _ cy g k
  have t := r.size
  obtain ⟨a,e⟩ := tail_tight r.tailL (by omega)
  obtain ⟨b,d⟩ := tail_tight r.tailR (by omega)
  have same : r.newCycle.size = u.cyc.size := by omega
  exact ⟨a,b,e,d,a ▸ G.sym r.se,b ▸ r.et,same,fun D p q w =>
    Nat.le_trans (Nat.le_of_eq same) (short D p q w)⟩

theorem switched_choice (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (short : Shortest u) (r : Cut u f) :
    ∃ v : Choice G M, v.cyc = r.newCycle ∧ v.edge = f ∧ Shortest v := by
  obtain ⟨cy,g,l,miss,_⟩ := r.swap h
  have a := u.single
  have eq : score u.cyc M = score r.newCycle M := by omega
  have b : Best G M r.newCycle := ⟨cy,g,eq ▸ u.best.2.2.1,fun D p q =>
    Nat.le_trans (u.best.2.2.2 D p q) (Nat.le_of_eq eq)⟩
  obtain ⟨e,_,_,uniq⟩ := missing l
  have fe := uniq f r.inc miss
  obtain ⟨pr⟩ := bp h k mx b r.inc miss (fun x i m => (uniq x i m).trans fe.symm)
  exact ⟨⟨_,_,b,l,r.inc,miss,pr⟩,rfl,rfl,(switch48 h short r).2.2.2.2.2.2.2⟩

/- 4.9, one orientation. For d=2, offsets are measured from the exchanged
   boundary. In the same-direction case a wrong color yields a forbidden ring. -/
def Stable (G : Graph n) (M : Matching n) (d q : Nat) (before after : Prop) :=
  (d = 2 ∧ ∃ i, (before ↔ 2*i < q) ∧ (after ↔ 2*i < q)) ∨
  (before → ¬ after → Nonempty (Ring G M))

theorem stable_color {d q : Nat} {A B : Prop} (mx : Maximal G M)
    (h : Stable G M d q A B) (a : A) : B := by
  rcases h with ⟨_,i,p,t⟩|r
  · exact t.mpr (p.mp a)
  · apply Classical.byContradiction
    intro b
    obtain ⟨w⟩ := r a b
    exact mx.1 (ring_cycle w)

theorem local49 {v : Choice G M} {g : Edge n} (h : Hyp G M) (mx : Maximal G M)
    (short : Shortest v) (vf : v.edge = f) (r : Cut u g)
    (red : u.pr.col.red g.1) (blue : u.pr.col.blue g.2)
    (left : Stable G M u.mixed (score u.cyc M) (u.pr.col.red g.1) (v.pr.col.red g.1))
    (right : Stable G M u.mixed (score u.cyc M) (u.pr.col.blue g.2) (v.pr.col.blue g.2))
    (openG : v.pr.col.red g.1 → v.pr.col.blue g.2 →
      ∃ t : Cut v g, (r.x ≠ f.1 → r.x ≠ f.2 → t.x = r.x) ∧
        (r.y ≠ f.1 → r.y ≠ f.2 → t.y = r.y)) :
    (r.x ≠ f.1 → r.x ≠ f.2 → G.adj f.1 r.x) ∧
    (r.y ≠ f.1 → r.y ≠ f.2 → G.adj f.2 r.y) := by
  obtain ⟨t,x,y⟩ := openG (stable_color mx left red) (stable_color mx right blue)
  obtain ⟨_,_,_,_,a,b,_⟩ := switch48 h short t
  rw [vf] at a b
  exact ⟨fun p q => (x p q) ▸ a,fun p q => (y p q) ▸ b⟩
end LW
