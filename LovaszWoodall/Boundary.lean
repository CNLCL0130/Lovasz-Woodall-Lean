import LovaszWoodall.FinalSplice
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q : Trace n}
  {f g : Edge n} {u : Choice G M} {a b x y : V n}

/-- Connectivity on the original cycle with two named edges removed. -/
def Across (C : Trace n) (f g : Edge n) (a b : V n) :=
  ∀ S : Region n, (∀ i j, C.e (i,j) → ¬ Same f i j → ¬ Same g i j → (S i ↔ S j)) →
    (S a ↔ S b)

theorem Across.sym (p : Across C f g a b) : Across C f g b a :=
  fun S h => (p S h).symm

theorem Across.flipEdges (p : Across C f g a b) : Across C g f a b :=
  fun S h => p S (fun i j hit l r => h i j hit r l)

theorem Across.join (p : Across C f g a x) (q : Across C f g x b) : Across C f g a b :=
  fun S h => (p S h).trans (q S h)

theorem segment_cross (seg : OnSegment G M C a b) (mf : f ∈ M) (mg : g ∈ M) :
    Across C f g a b := by
  obtain ⟨ha,hb,T,p⟩ := seg
  clear ha hb
  intro S h
  induction p with
  | one => exact Iff.rfl
  | join _ _ e _ i j => exact i.trans ((h _ _ e.2 (e.1.2 _ mf) (e.1.2 _ mg)).trans j)

theorem connected_parallel (h : Hyp G M) (s : Shortest u) {r : Cut u f}
    (hr : ExactCut r) (mg : MixedAt u g) (ne : g ≠ f)
    (reach : Across u.cyc f g f.2 g.1) : Parallel r g := by
  have hg := r.kept g mg.1 ne (fun e => u.missed (e ▸ mg.2.1))
  obtain ⟨i,j,U,W,o,p,q,d,eq⟩ := splitEdge r.path hg
  rcases o with ⟨l,k⟩|⟨l,k⟩
  · subst i; subst j; exact ⟨_,_,p,q,d,eq⟩
  exfalso
  subst i; subst j
  obtain ⟨sx,ty,_⟩ := switch48 h s r
  have outside := r.excludes
  rw [eq] at outside
  have na : ¬ U.v f.1 := fun m => outside.1 (Or.inl m)
  have nb : ¬ W.v f.2 := fun m => outside.2 (Or.inr m)
  have ab : f.1 ≠ f.2 := fun e =>
    G.ir _ (e ▸ h.mat.1 _ r.inc : G.adj f.2 f.2)
  let S : Region n := fun z => U.v z ∨ z = f.2
  have neg : ∀ z, W.v z → ¬ S z := by
    intro z hz t
    exact t.elim (fun v => d z v hz) (fun e => nb (e ▸ hz))
  apply neg _ q.ends.1
  apply (reach S ?_).mp (Or.inr rfl)
  intro v w hit nf ng
  have atEnd : ∀ z t, u.cyc.e (z,t) → ¬Same f z t → (z=f.1 ∨ z=f.2) → (S z ↔ S t) := by
    intro z t e no e'
    rcases e' with l|l <;> subst z
    · have other := only_other u.best.1 (show u.cyc.e (f.1,f.2) from r.seen)
        e hr.1 (fun u => no (Or.inl ⟨rfl,u.symm⟩)) hr.2.2.1
      rw [other,← sx]
      exact iff_of_false (fun l => l.elim na ab) (neg _ q.ends.2)
    · have other := only_other u.best.1
        (reverse_cycle u.best.1 (show u.cyc.e (f.1,f.2) from r.seen)) e hr.2.1
        (fun u => no (Or.inr ⟨u.symm,rfl⟩)) hr.2.2.2.1
      rw [other,← ty]
      exact iff_of_true (Or.inr rfl) (Or.inl p.ends.1)
  by_cases ev : v=f.1 ∨ v=f.2
  · exact atEnd _ _ hit nf ev
  by_cases ew : w=f.1 ∨ w=f.2
  · exact (atEnd _ _ (reverse_cycle u.best.1 hit) (fun l => nf (flip.mp l)) ew).symm
  have t := hr.2.2.2.2.2.1 v w hit (fun l => ev (Or.inl l)) (fun l => ew (Or.inl l))
    (fun l => ev (Or.inr l)) (fun l => ew (Or.inr l))
  rw [eq] at t
  change U.e (v,w) ∨ W.e (v,w) ∨ (v=g.2 ∧ w=g.1) ∨ (v=g.1 ∧ w=g.2) at t
  rcases t with m|m|m|m
  · exact iff_of_true (Or.inl (p.inc m).1) (Or.inl (p.inc m).2)
  · exact iff_of_false (neg _ (q.inc m).1) (neg _ (q.inc m).2)
  · exact (ng (Or.inr ⟨m.2.symm,m.1.symm⟩)).elim
  · exact (ng (Or.inl ⟨m.1.symm,m.2.symm⟩)).elim
end LW
