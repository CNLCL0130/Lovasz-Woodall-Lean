import LovaszWoodall.Minimal46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v : V n} {P Q : Trace n}
  {d : Strip S g x y}

def Common (S : Scene n) (x : V n) := S.C.v x ∧ ∀ a, S.D a → S.G.adj a x

theorem other (S : Scene n) (a : V n) : ∃ b, S.D b ∧ b ≠ a := by
  by_cases e : S.f.1=a
  · exact ⟨_,S.core.1.right,fun k => S.ne (e.trans k.symm)⟩
  exact ⟨_,S.core.1.left,e⟩

theorem Common.only (h : S.Common x) (da : S.D a) (e : S.G.adj a y)
    (s : OnSegment S.G S.M S.C x y) : x=y := by
  obtain ⟨b,m,ne⟩ := S.other a
  exact separate m da ne _ _ (init ⟨h.1,.inl (h.2 b m)⟩) (init ⟨s.2.1,.inl e⟩) s

theorem common_of_unique (da : S.D a) (cx : S.C.v x) (ax : S.G.adj a x)
    (only : ∀ i, S.G.adj a i → OnSegment S.G S.M S.C x i → i=x) : S.Common x := by
  obtain ⟨L,len,all,_⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  have t := tight T len all
  obtain ⟨r,m,v⟩ := all x cx
  by_cases big : Big S r
  · obtain ⟨b,db,i,j,ne,l,k,p,q⟩ := big
    have eq : b=a := by
      apply Classical.byContradiction
      intro e
      have s := separate da db (Ne.symm e)
      have z : S.marks a x := init ⟨cx,.inl ax⟩
      exact ne ((s _ _ z p.1 (r.seg S.o.1 v l)).symm.trans (s _ _ z q.1 (r.seg S.o.1 v k)))
    subst b
    exact (ne ((only _ (t.adj da p) (r.seg S.o.1 v l)).trans
      (only _ (t.adj da q) (r.seg S.o.1 v k)).symm)).elim
  obtain ⟨i,h,vi⟩ := T.single r m big
  have z : ∀ b, S.D b → S.G.adj b i := fun b db =>
    t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr h))))
  exact ⟨cx,only i (z a da) (r.seg S.o.1 v vi) ▸ z⟩

theorem seg_ind {G : Graph n} {C : Trace n} {M : Matching n} {A : Region n}
    (s : OnSegment G M C x y) (start : A x)
    (step : ∀ i j, A i → C.e (i,j) → Free M i j → A j) : A y := by
  obtain ⟨cx,cy,_,p⟩ := s; clear cx cy
  induction p with
  | one => exact start
  | join _ _ e _ l r => exact r (step _ _ (l start) e.2 e.1.2)

theorem seg_parts {G : Graph n} {C : Trace n} {M : Matching n} {f : Edge n}
    (p : Path G.adj x y P) (q : Path G.adj a b Q) (off : Apart P.v Q.v)
    (mf : f ∈ M) (mg : g ∈ M) (hp : P.e f) (hq : Q.e g)
    (edges : ∀ i, C.e i → P.e i ∨ Q.e i ∨ Same i x a ∨ Same i y b)
    (s : OnSegment G M C x u) : WalkIn M P x u ∨ WalkIn M Q a u := by
  apply seg_ind (A:=fun i => WalkIn M P x i ∨ WalkIn M Q a i) s (.inl (fun _ h _ => h))
  intro i j h e fr
  have l : WalkIn M P x i → P.v i := fun z => z P.v p.ends.1 (fun _ _ _ m _ => (p.inc m).2)
  have r : WalkIn M Q a i → Q.v i := fun z => z Q.v q.ends.1 (fun _ _ _ m _ => (q.inc m).2)
  rcases edges _ e with k|k|(⟨ij,jj⟩|⟨ij,jj⟩)|(⟨ij,jj⟩|⟨ij,jj⟩)
  · have w := h.resolve_right (fun z => off _ (p.inc k).1 (r z))
    exact .inl (fun A m t => t _ _ (w A m t) k fr)
  · have w := h.resolve_left (fun z => off _ (l z) (q.inc k).1)
    exact .inr (fun A m t => t _ _ (w A m t) k fr)
  · exact .inr (fun A m _ => (show j=a from jj).symm ▸ m)
  · exact .inl (fun A m _ => (show j=x from jj).symm ▸ m)
  · change i=y at ij; subst i
    exact (barrier p mf hp (h.resolve_right (fun z => off _ p.ends.2 (r z)))).elim
  change i=b at ij; subst i
  exact (barrier q mg hq (h.resolve_left (fun z => off _ (l z) q.ends.2))).elim

theorem Swap.left_common (r : Swap d a b) (min : FixedMin S.G S.M S.f S.C)
    (h : S.Common x) : r.scene.Common x := by
  have w := (r.ends min).1
  apply common_of_unique (S:=r.scene) w (.inl d.p.ends.1) (cy_adj S.o.1 d.l.link)
  intro i e s
  obtain ⟨f,m,hf⟩ := d.hit
  have off : Apart d.P.v r.Q.v := fun _ v k => S.core.1.off _ (r.sub _ k) (d.sub _ v)
  rcases seg_parts d.p r.q off m S.mf hf r.hit (fun _ e => by
      rcases e with (l|l|l)|l
      · exact .inl l
      · exact .inr (.inl l)
      · exact .inr (.inr (.inr l))
      exact .inr (.inr (.inl l))) s with z|z
  · exact d.chord_left min e z
  have qi := z r.Q.v r.q.ends.1 (fun _ _ _ k _ => (r.q.inc k).2)
  have eq := h.only (r.sub _ qi) (S.G.sym e) (d.l.seg S.o.1 d.l.p.ends.2)
  exact (d.l.out (Eq.mp (congrArg d.l.U.v eq.symm) d.l.p.ends.2)).elim

theorem Swap.right_common (r : Swap d a b) (min : FixedMin S.G S.M S.f S.C)
    (h : S.Common y) : r.scene.Common y := by
  have w := (r.ends min).2
  apply common_of_unique (S:=r.scene) w (.inl d.p.ends.2) (cy_adj S.o.1 d.r.link)
  intro i e s
  obtain ⟨f,m,hf⟩ := d.hit
  have off : Apart d.P.v r.Q.v := fun _ v k => S.core.1.off _ (r.sub _ k) (d.sub _ v)
  rcases seg_parts (reversePath d.p) (reversePath r.q) off m S.mf hf r.hit (fun _ e => by
      rcases e with (l|l|l)|l
      · exact .inl l
      · exact .inr (.inl l)
      · exact .inr (.inr (.inl l))
      exact .inr (.inr (.inr l))) s with z|z
  · exact d.chord_right min e z
  have qi := z r.Q.v r.q.ends.2 (fun _ _ _ k _ => (r.q.inc k).2)
  have eq := h.only (r.sub _ qi) (S.G.sym e) (d.r.seg S.o.1 d.r.p.ends.2)
  exact (d.r.out (Eq.mp (congrArg d.r.U.v eq.symm) d.r.p.ends.2)).elim
end LW.Block.Scene
