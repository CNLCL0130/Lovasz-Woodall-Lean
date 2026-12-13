import LovaszWoodall.Cut46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b : V n} {P : Trace n}

theorem rebase (mg : g ∈ S.M) (cy : Cycle S.G.adj P) (off : ¬ P.v g.1 ∧ ¬ P.v g.2)
    (keep : ∀ i ∈ S.M, i ≠ g → P.e i) :
    Best S.G S.M P ∧ Omits S.G S.M g P := by
  have no : ¬ P.e g := fun e => off.1 (cy.inc e).1
  have good : Good S.M P := by
    intro i mi
    by_cases e : i=g
    · subst i; exact .inr off
    exact .inl (keep i mi e)
  have eq := one_missing_score (matching_nd S.h.mat) mg no keep
  have := S.one; have := S.k
  exact ⟨⟨cy,good,by omega,fun D c d => by have := S.best.2.2.2 D c d; omega⟩,
    cy,good,no,fun i m e => Classical.byContradiction (fun h => e (keep _ m h))⟩

structure Swap (d : Strip S g x y) (a b : V n) where
  Q : Trace n
  q : Path S.G.adj a b Q
  sub : ∀ i, Q.v i → S.D i
  hit : Q.e S.f
  xa : S.G.adj x a
  by' : S.G.adj b y
  E : Region n
  core : MaxCore S.G (close (glue d.P Q y b) x a) g E
  best : Best S.G S.M (close (glue d.P Q y b) x a)
  om : Omits S.G S.M g (close (glue d.P Q y b) x a)

variable {d : Strip S g x y}
def Swap.scene (r : Swap d a b) : Scene n :=
  ⟨S.G,S.M,close (glue d.P r.Q y b) x a,g,r.E,S.h,S.k,S.mx,r.best,d.mg,r.om,r.core⟩

theorem Strip.swap (d : Strip S g x y) (da : S.D a) (db : S.D b)
    (ne : a ≠ b) (ax : S.G.adj a x) (by' : S.G.adj b y) : Nonempty (Swap d a b) := by
  obtain ⟨Q,q,sub,hit⟩ := S.core.1.join a b da db ne
  have sep : Apart d.P.v Q.v := fun i m h => S.core.1.off _ (sub _ h) (d.sub _ m)
  let C := close (glue d.P Q y b) x a
  have cy : Cycle S.G.adj C := by
    refine ⟨_,_,_,d.p.join (reversePath q) (S.G.sym by') sep,ax,?_,rfl⟩
    have := d.p.size_pos; have := q.size_two ne
    change 3 ≤ d.P.size + Q.size; omega
  have out : ∀ i, S.C.v i → ¬ d.P.v i → ¬ C.v i :=
    fun i h m z => Or.elim z m (fun k => S.core.1.off _ (sub _ k) h)
  have l := out _ (S.o.1.inc d.seen).1 (d.left _ d.l.p.ends.1)
  have r := out _ (S.o.1.inc d.seen).2 (d.right _ d.r.p.ends.1)
  have keep : ∀ i ∈ S.M, i ≠ g → C.e i := by
    intro i m ne
    by_cases e : i=S.f
    · subst i; exact .inl (.inr (.inl hit))
    exact .inl (.inl (d.kept _ m ne e))
  obtain ⟨best,o⟩ := rebase (S:=S) d.mg cy ⟨l,r⟩ keep
  obtain ⟨E,h⟩ := maximal (S.h.mat.1 _ d.mg) l r
  exact ⟨⟨_,q,sub,hit,S.G.sym ax,by',_,h,best,o⟩⟩

theorem Swap.off_left (r : Swap d a b) : Apart d.l.U.v r.scene.C.v :=
  fun i h t => Or.elim t (d.left i h) (fun m => S.core.1.off _ (r.sub _ m) (d.l.sub _ h))

theorem Swap.off_right (r : Swap d a b) : Apart d.r.U.v r.scene.C.v :=
  fun i h t => Or.elim t (d.right i h) (fun m => S.core.1.off _ (r.sub _ m) (d.r.sub _ h))

theorem Swap.common_path (r : Swap d a b) :
    Apart d.P.v S.D ∧ Apart d.P.v r.E ∧ ∀ i ∈ S.M, d.P.e i ∨ i=S.f ∨ i=g := by
  refine ⟨fun _ m h => S.core.1.off _ h (d.sub _ m),
    fun _ m h => r.core.1.off _ h (.inl m),?_⟩
  intro i m
  by_cases f : i=S.f
  · exact .inr (.inl f)
  by_cases e : i=g
  · exact .inr (.inr e)
  exact .inl (d.kept _ m e f)

theorem select_tight (S : Scene n) : ∃ L, ∃ T : Allocation S L, Tight S L T := by
  obtain ⟨L,len,all,_⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  exact ⟨_,_,tight T len all⟩

theorem gap_label {u i : V n} (l : Gap S.G S.M S.C u x)
    (da : S.D a) (ax : S.G.adj a x) (db : S.D b) (bi : S.G.adj b i)
    (v : l.U.v i) : a=b := by
  apply Classical.byContradiction
  intro ne
  have eq := separate da db ne x i
    (init ⟨(S.o.1.inc l.link).2,.inl ax⟩) (init ⟨l.sub _ v,.inl bi⟩) (l.seg S.o.1 v)
  exact l.out (eq.symm ▸ v)

theorem carry {G : Graph n} {A B : Region n} (p : Path G.adj a b P)
    (sub : ∀ i, P.v i → A i) (start : B a)
    (step : ∀ i j, A i → A j → G.adj i j → B i → B j) : B b := by
  induction p with
  | one => exact start
  | join l r e _ ih jh =>
    exact jh (fun _ m => sub _ (.inr m))
      (step _ _ (sub _ (.inl l.ends.2)) (sub _ (.inr r.ends.1)) e
        (ih (fun _ m => sub _ (.inl m)) start))

theorem Swap.disjoint (r : Swap d a b) : Apart S.D r.E := by
  intro i di ei
  have out : ∀ j, r.E j → ¬ r.Q.v j := fun j v m => r.core.1.off _ v (.inr m)
  have many : 3 ≤ (enum S.D).length := by
    have := S.two
    apply Classical.byContradiction
    intro no
    have p := Tight.pair_of_two (S:=S) (by omega)
    exact out i ei ((p.2.2.2 i di).elim
      (fun eq => eq.symm ▸ (r.q.inc r.hit).1) (fun eq => eq.symm ▸ (r.q.inc r.hit).2))
  obtain ⟨L,T,t⟩ := select_tight S
  have step : ∀ u v, r.E u → r.E v → S.G.adj u v → S.D u → S.D v := by
    intro u v eu ev e du
    rcases S.near e with dv|m|h
    · exact dv
    · rcases d.all v (marked m.1) with l|k|z
      · have eq := gap_label d.l (r.sub _ r.q.ends.1) (S.G.sym r.xa) du e l
        exact (out _ eu (eq ▸ r.q.ends.1)).elim
      · have eq := gap_label d.r (r.sub _ r.q.ends.2) r.by' du e k
        exact (out _ eu (eq ▸ r.q.ends.2)).elim
      exact (r.core.1.off _ ev (.inl z)).elim
    exact (t.empty many du h).elim
  have ne : i ≠ g.1 := fun e => S.core.1.off _ (e ▸ di) (S.o.1.inc d.seen).1
  obtain ⟨_,p,s,_⟩ := r.core.1.join _ _ ei r.core.1.left ne
  exact S.core.1.off _ (carry (B:=S.D) p s di step) (S.o.1.inc d.seen).1
end LW.Block.Scene
