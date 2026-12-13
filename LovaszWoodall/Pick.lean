import LovaszWoodall.Duel
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

theorem twin.off (m : F.twin C U x) (t : F.Top C) (s : Separated F.G F.M C U W)
    (v : OnSegment F.G F.M C x y) : ¬ W y := by
  obtain ⟨i,j,e,l,r,p,q⟩ := m
  intro k
  exact e ((s _ _ l k (segment_chain t.cy p v)).trans (s _ _ r k (segment_chain t.cy q v)).symm)

theorem twin.move (m : F.twin C U x) (t : F.Top C) (s : OnSegment F.G F.M C x y) : F.twin C U y := by
  obtain ⟨i,j,e,l,r,p,q⟩ := m
  exact ⟨_,_,e,l,r,segment_chain t.cy s p,segment_chain t.cy s q⟩
def pick (F : Context n) (C : Trace n) (U : Region n) (x : V n) :=
  ∃ i, U i ∧ OnSegment F.G F.M C x i ∧ i ≠ x
theorem twin.pick (m : F.twin C U x) : F.pick C U x := by
  obtain ⟨i,j,e,l,r,p,q⟩ := m
  by_cases u : i=x
  · exact ⟨_,r,q,fun k => e (u.trans k.symm)⟩
  exact ⟨_,l,p,u⟩
noncomputable def wt (F : Context n) (C : Trace n) (U W : Region n) (x : V n) :=
  (if F.pick C U x then 1 else 0) + (if F.pick C W x then 1 else 0)

namespace Picture
variable (p : F.Picture C U W)
include p
theorem swap : F.Picture C W U := by
  refine ⟨p.t,fun _ _ r l s => (p.sep _ _ l r (seg_sym p.t.cy s)).symm,
    p.right,p.left,p.rsize,p.lsize,?_,?_⟩
  · intro i m
    rcases p.rich _ m with l|r|⟨j,s,l,r⟩
    · exact .inr (.inl l)
    · exact .inl r
    exact .inr (.inr ⟨_,s,r,l⟩)
  obtain ⟨i,m⟩ := p.some; exact ⟨_,m.symm⟩

theorem private_count (u : F.twin C U x) : card (both U W) + 2 ≤ F.q := by
  obtain ⟨i,j,e,l,r,a,b⟩ := u
  have s : F.twin C U x := ⟨_,_,e,l,r,a,b⟩
  have ni := s.off p.t p.sep a
  have nj := s.off p.t p.sep b
  let D := fun z => both U W z ∨ z=i
  have := card_strict (A:=both U W) (B:=D) (fun _ m => .inl m) (.inr rfl) (fun m => ni m.2)
  have := card_strict (A:=D) (B:=U) (fun _ m => m.elim And.left (fun h => h.symm ▸ l)) r
    (fun m => m.elim (fun k => nj k.2) (Ne.symm e))
  have := p.lsize
  omega
theorem common_count : card (both U W)+2 ≤ F.q := by
  obtain ⟨_,m|m⟩ := p.some
  · exact p.private_count m
  have e : both U W=both W U := by funext i; exact propext and_comm
  rw [e]; exact p.swap.private_count m

theorem only (c : C.v x) : F.twin C U x ↔ F.pick C U x ∧ ¬ F.pick C W x := by
  constructor
  · intro k
    exact ⟨k.pick,fun ⟨_,w,v,_⟩ => k.off p.t p.sep v w⟩
  rintro ⟨⟨i,m,s,ne⟩,no⟩
  rcases p.rich x c with l|r|⟨j,q,_,w⟩
  · exact l
  · exact (no r.pick).elim
  exact (no ⟨_,w,q,fun e => ne ((p.sep _ _ m w (segment_chain p.t.cy s q)).trans e)⟩).elim

theorem row_weight (s : OnSegment F.G F.M C x y) (ne : x ≠ y) :
    2 ≤ F.wt C U W x + F.wt C U W y := by
  rcases p.rich x s.1 with l|r|⟨i,q,u,w⟩
  · simp only [wt,if_pos l.pick,if_pos (l.move p.t s).pick]; omega
  · simp only [wt,if_pos r.pick,if_pos (r.move p.t s).pick]; omega
  by_cases e : i=x
  · have n : i ≠ y := e.symm ▸ ne
    have a : F.pick C U y := ⟨_,u,segment_chain p.t.cy s q,n⟩
    have b : F.pick C W y := ⟨_,w,segment_chain p.t.cy s q,n⟩
    simp only [wt,if_pos a,if_pos b]; omega
  have a : F.pick C U x := ⟨_,u,q,e⟩
  have b : F.pick C W x := ⟨_,w,q,e⟩
  simp only [wt,if_pos a,if_pos b]; omega

theorem row_sum (L : List (Row F.G F.M C)) (nd : (ends L).Nodup) :
    2*L.length ≤ ((ends L).map (F.wt C U W)).sum := by
  induction L with
  | nil => simp [ends,pairsEnds]
  | cons r L ih =>
    have ne := Division.row_ne (F:=F) _ nd r (by simp)
    change (r.a::r.b::ends L).Nodup at nd
    have t := ih (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have l := p.row_weight (r.seg p.t.cy r.p.ends.1 r.p.ends.2) ne
    change 2*(L.length+1) ≤ F.wt C U W r.a + (F.wt C U W r.b + ((ends L).map (F.wt C U W)).sum)
    omega
end Picture
end LW.Multi.Context
