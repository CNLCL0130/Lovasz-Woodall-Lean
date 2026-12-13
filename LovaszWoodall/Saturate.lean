import LovaszWoodall.FanTrim
namespace LW.Fan
variable {n : Nat} {G : Graph n} {R : List (V n)} {x r s v a b : V n}
  {P Q U W : Trace n} {X : Region n} {M : Matching n}

def Candidate (G : Graph n) (X : Region n) (M : Matching n)
    (R : List (V n)) (x : V n) (P : Trace n) :=
  ∃ r ∈ R, Path G.adj x r P ∧ Anchored X P r ∧ Through M P

def gone (c : V n → V n) (P : Trace n) : Trace n :=
  {P with e := fun i => c i.1 ≠ c i.2 ∧ ¬ P.e i}

theorem optimal (F : System G x R X) (ex : ∃ P, Candidate G X M R x P) :
    ∃ P, Candidate G X M R x P ∧ ∀ Q, Candidate G X M R x Q →
      (∀ i j, Q.e (i,j) → F.color i ≠ F.color j → P.e (i,j)) →
      (∀ i j, P.e (i,j) → F.color i ≠ F.color j → Q.e (i,j)) := by
  obtain ⟨P,p,m⟩ := attain (Candidate G X M R x) (fun P => score (gone F.color P) (pairs n))
    (pairs n).length (fun _ _ => count_le _ _) ex
  refine ⟨P,p,?_⟩
  intro Q q le i j h d
  obtain ⟨a,b⟩ := score_mono (M:=pairs n) (C:=gone F.color P) (D:=gone F.color Q)
    (fun e _ o => ⟨o.1,fun l => o.2 (le e.1 e.2 l o.1)⟩)
  exact Classical.byContradiction (fun miss =>
    (b (Nat.le_antisymm a (m Q q)) (i,j) (all_pairs _ _) ⟨d,miss⟩).2 h)

theorem close_root (F : System G x R X) (mr : r ∈ R) (p : Path G.adj x r P)
    (anchor : Anchored X P r) (cov : Through M P)
    (l : Link G P F.color r x) : Goal G M := by
  have ne : x ≠ r := fun eq => F.boundary.1 r mr (eq ▸ F.root)
  have sz := p.size_two ne
  cases l with
  | direct e =>
    refine ⟨_,⟨_,_,_,p,e,?_,rfl⟩,fun i m => .inl (cov i m)⟩
    obtain ⟨z,h,nz⟩ := anchor
    rcases peel (reversePath p) with ⟨eq,_⟩|⟨b,T,t,_,_,rfl⟩
    · exact (ne eq.symm).elim
    have zb := path_unique (reversePath p) h (y:=b) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    have := t.size_two (fun eq => nz ((zb.trans eq).symm ▸ F.root))
    simp only [glue,point]; omega
  | via t e d sep _ =>
    refine ⟨_,⟨_,_,_,p.join t e sep.symm,d,?_,rfl⟩,fun i m => .inl (.inl (cov i m))⟩
    have := t.size_pos
    simp only [glue]; omega

theorem mono_same {f : Edge n} {c : V n → V n} (h : Same f a b)
    (e : c a = c b) : c f.1 = c f.2 := by
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact e
  exact e.symm

theorem reconnect (F : System G x R X) (mr : r ∈ R) (cv : F.color v = r)
    (l : Link G P F.color r v) (u : Path G.adj x v U) (q : Path G.adj s r Q)
    (sub : ∀ i, U.v i ∨ Q.v i → P.v i) (dis : Apart U.v Q.v) :
    ∃ T, Path G.adj x s T ∧ (∀ e, U.e e ∨ Q.e e → T.e e) ∧
    ∀ i j, T.e (i,j) → F.color i ≠ F.color j → U.e (i,j) ∨ Q.e (i,j) := by
  have cr := F.fix _ mr
  cases l with
  | direct e =>
    refine ⟨_,u.join (reversePath q) (G.sym e) dis,fun _ m => Or.imp_right Or.inl m,?_⟩
    intro i j m d
    rcases (show U.e (i,j) ∨ Q.e (i,j) ∨ Same (i,j) v r from m) with h|h|h
    · exact .inl h
    · exact .inr h
    exact (d (mono_same h (cv.trans cr.symm))).elim
  | @via a b W w ra bv off col =>
    have d₁ : Apart U.v W.v := fun i m h => off i h (sub _ (.inl m))
    have d₂ : Apart (glue U W v b).v Q.v :=
      fun i m h => Or.elim m (fun k => dis i k h) (fun k => off i k (sub _ (.inr h)))
    refine ⟨_,(u.join (reversePath w) (G.sym bv) d₁).join (reversePath q) (G.sym ra) d₂,
      fun _ m => Or.imp Or.inl Or.inl m,?_⟩
    intro i j m d
    rcases (show (U.e (i,j) ∨ W.e (i,j) ∨ Same (i,j) v b) ∨ Q.e (i,j) ∨
      Same (i,j) a r from m) with (h|h|h)|h|h
    · exact .inl h
    · exact (d ((col _ (w.inc h).1).trans (col _ (w.inc h).2).symm)).elim
    · exact (d (mono_same h (cv.trans (col _ w.ends.2).symm))).elim
    · exact .inr h
    exact (d (mono_same h ((col _ w.ends.1).trans cr.symm))).elim

theorem fan_rotation (F : System G x R X) (free : ∀ i ∈ M, Outside X i)
    (ex : ∃ P, Candidate G X M R x P) : Goal G M := by
  obtain ⟨P,⟨r,mr,p,anchor,cov⟩,opt⟩ := optimal F ex
  obtain ⟨v,mv,a,l⟩ := contact F mr p.ends.1
  rcases a with rfl|⟨xv,cv⟩
  · exact close_root F mr p anchor cov l
  have vr : v ≠ r := fun eq => F.boundary.1 _ mr (eq ▸ xv)
  obtain ⟨c,U,W,u,w,e,d,rfl⟩ := split_vertex p mv vr
  obtain ⟨z,rz,nz⟩ := anchor
  have zW : W.e (r,z) := by
    rcases (show U.e (r,z) ∨ W.e (r,z) ∨ (r=v ∧ z=c) ∨ (r=c ∧ z=v) from rz) with h|h|h|h
    · exact (d _ (u.inc h).1 w.ends.2).elim
    · exact h
    · exact (vr h.1.symm).elim
    exact (nz (h.2.symm ▸ xv)).elim
  have st : c ∈ R ∨ X c := (Classical.em (X c)).symm.imp_left (F.boundary.2 v xv c e)
  obtain ⟨s,Q,q,ms,anc,sub,edges,keep,hue⟩ := trim F w st
    ⟨_,zW,F.boundary.1 _ mr,nz⟩
  obtain ⟨T,t,carry,mono⟩ := reconnect F mr cv l u q
    (fun i h => Or.imp_right (sub i) h) (fun i h k => d i h (sub _ k))
  have candidate : Candidate G X M R x T := by
    refine ⟨_,ms,t,?_,?_⟩
    · obtain ⟨j,a,b⟩ := anc
      exact ⟨_,carry _ (.inr a),b⟩
    intro f m
    apply carry
    rcases (show U.e f ∨ W.e f ∨ Same f v c from cov f m) with h|h|⟨h,_⟩|⟨_,h⟩
    · exact .inl h
    · exact .inr (keep f h (free f m))
    · exact ((free f m).1 (h.symm ▸ xv)).elim
    exact ((free f m).2 (h.symm ▸ xv)).elim
  have back := opt T candidate (fun i j h ne =>
    Or.imp_right (fun m => Or.inl (edges _ m)) (mono i j h ne))
  have vc : F.color v = F.color c := by
    apply Classical.byContradiction
    intro ne
    rcases mono v c (back v c (.inr (.inr (.inl ⟨rfl,rfl⟩))) ne) ne with h|h
    · exact d _ (u.inc h).2 w.ends.1
    exact d _ u.ends.2 (sub _ (q.inc h).1)
  have cs := hue (by
    intro i j m ne
    exact (mono i j (back _ _ (.inr (.inl m)) ne) ne).resolve_left
      (fun k => d _ (u.inc k).1 (w.inc m).1))
  have rs : r=s := cv.symm.trans (vc.trans (cs.trans (F.fix s ms)))
  obtain ⟨o,h,_⟩ := anc
  subst s
  rcases peel q with ⟨_,rfl⟩|⟨_,_,k,_,no,_⟩
  · exact False.elim h
  exact (no k.ends.2).elim

theorem start_path (h : Hyp G M) (mx : Maximal G M) (ne : x ≠ a) (na : ¬ G.adj x a)
    (free : ∀ i ∈ M, Outside X i) (hx : X x) :
    ∃ P, Path G.adj x a P ∧ Through M P := by
  obtain ⟨C,cy,cov,hit⟩ := forced mx ne na
  obtain ⟨P,p,rfl⟩ := openEdge cy hit
  change Path _ x a P at p
  have carry : Through M P := by
    intro i mi
    apply Or.resolve_right (cov i mi)
    rintro (⟨l,_⟩|⟨_,l⟩)
    · exact (free i mi).1 (l.symm ▸ hx)
    exact (free i mi).2 (l.symm ▸ hx)
  refine ⟨P,p.remove_new ne ?_,carry⟩
  intro edge
  rcases peel p with ⟨eq,_⟩|⟨b,T,t,_,off,rfl⟩
  · exact ne eq
  have ab := path_unique p edge (y:=b) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  subst b
  obtain ⟨i,mi⟩ := List.exists_mem_of_length_pos h.pos
  have it : T.e i := by
    rcases (show False ∨ T.e i ∨ Same i x a from carry i mi) with k|k|⟨k,_⟩|⟨_,k⟩
    · contradiction
    · exact k
    · exact ((free i mi).1 (k.symm ▸ hx)).elim
    exact ((free i mi).2 (k.symm ▸ hx)).elim
  rcases peel t with ⟨_,rfl⟩|⟨_,_,k,_,no,_⟩
  · exact False.elim it
  exact no k.ends.2

/-- Lemma 3.1, including both internal and boundary nonedges.
The boundary may be any list of k vertices containing the external neighborhood. -/
theorem saturation (h : Hyp G M) (mx : Maximal G M) (size : R.length ≤ M.length)
    (bd : Boundary G X R) (free : ∀ i ∈ M, Outside X i)
    (hx : X x) (ha : a ∈ R ∨ X a) (ne : x ≠ a) : G.adj x a := by
  apply Classical.byContradiction
  intro na
  have conn : KConnected G R.length :=
    ⟨Nat.lt_of_le_of_lt size h.conn.1,fun L l => h.conn.2 L (Nat.lt_of_lt_of_le l size)⟩
  obtain ⟨F⟩ := make conn hx bd
  obtain ⟨P,p,cov⟩ := start_path h mx ne na free hx
  obtain ⟨i,mi⟩ := List.exists_mem_of_length_pos h.pos
  obtain ⟨s,Q,q,ms,anc,_,_,k,_⟩ := trim F (reversePath p) ha ⟨_,cov i mi,free _ mi⟩
  exact mx.1 (fan_rotation F free ⟨_,s,ms,reversePath q,anc,fun j m => k j (cov j m) (free _ m)⟩)
end LW.Fan

namespace LW.Fan
variable {n : Nat} {G : Graph n} {M : Matching n} {X U F : List (V n)}
theorem complete_to (h : Hyp G M) (mx : Maximal G M)
    (size : U.length+F.length ≤ M.length)
    (free : ∀ i ∈ M, i.1 ∉ X ∧ i.2 ∉ X)
    (out : ∀ i ∈ U, i ∉ X) (dis : ∀ i ∈ F, i ∉ X)
    (loc : ∀ i ∈ X, ∀ j, G.adj i j → j ∈ U ∨ j ∈ F ∨ j ∈ X) :
    ∀ i ∈ X, ∀ j, j ∈ U ∨ j ∈ F → G.adj i j := by
  intro i mi j mj
  have bd : Boundary G (fun z => z ∈ X) (U++F) :=
    ⟨fun _ m => (List.mem_append.mp m).elim (out _) (dis _),
      fun a m b e no => List.mem_append.mpr ((loc a m b e).imp_right (fun v => v.resolve_right no))⟩
  have len : (U++F).length ≤ M.length := by simpa using size
  exact saturation h mx len bd free mi (.inl (List.mem_append.mpr mj))
    (fun eq => bd.1 j (List.mem_append.mpr mj) (eq ▸ mi))
end LW.Fan
