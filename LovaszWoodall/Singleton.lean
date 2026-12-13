import LovaszWoodall.Ports
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

theorem inner_union (t : F.Top C) (s : Separated F.G F.M C A B)
    (l : ∀ i, ¬ Inner F.G F.M C A i) (r : ∀ i, ¬ Inner F.G F.M C B i) :
    ∀ i, ¬ Inner F.G F.M C (union A B) i := by
  have split : ∀ x y, Band F.G F.M C (union A B) (x,y) →
      Band F.G F.M C A (x,y) ∨ Band F.G F.M C B (x,y) := by
    rintro x y ⟨u,v,P,m,k,p,sub,e⟩
    have ne : u ≠ v := by
      intro eq; subst v
      rcases peel p with ⟨_,rfl⟩|⟨_,_,w,_,o,_⟩
      · exact False.elim e
      exact o w.ends.2
    have cy := (t.cy.inc (sub _ e).1).1
    have seg : OnSegment F.G F.M C u v := by
      obtain ⟨z,Q,q,_,_,eq⟩ := (peel p).resolve_left (fun k => ne k.1)
      have cu : C.v u := (t.cy.inc (sub (u,z) (by rw [eq]; exact .inr (.inr (.inl ⟨rfl,rfl⟩)))).1).1
      obtain ⟨w,R,d,_,_,eq'⟩ := (peel (reversePath p)).resolve_left (fun k => ne k.1.symm)
      have cv : C.v v := (t.cy.inc (sub (v,w) (by rw [eq']; exact .inr (.inr (.inl ⟨rfl,rfl⟩)))).1).1
      exact ⟨cu,cv,_,along p (fun _ h => (sub _ h).1) (fun f g h => (sub _ h).2 f g (.inl ⟨rfl,rfl⟩))⟩
    rcases m with m|m <;> rcases k with k|k
    · exact .inl ⟨_,_,_,m,k,p,sub,e⟩
    · exact (ne (s _ _ m k seg)).elim
    · exact (ne (s _ _ k m (seg_sym t.cy seg)).symm).elim
    exact .inr ⟨_,_,_,m,k,p,sub,e⟩
  have off : ∀ x y z, Band F.G F.M C A (x,y) → Band F.G F.M C B (x,z) → False := by
    intro x y z m k
    obtain ⟨_,_,_,v,_,q,_⟩ := k.ends t.cy
    exact m.excludes t.cy s q v
  rintro i ⟨x,y,ne,h,k⟩
  rcases split _ _ h with u|u <;> rcases split _ _ k with v|v
  · exact l _ ⟨_,_,ne,u,v⟩
  · exact off _ _ _ u v
  · exact off _ _ _ v u
  exact r _ ⟨_,_,ne,u,v⟩

namespace Division
variable (h : F.Division C A (F.rest A))
include h
theorem flat (no : ∀ i, ¬ Inner F.G F.M C (F.ports C A) i) :
    h.rim A = F.ports C A := by
  have sub : ∀ i, h.marks A i → F.ports C A i := by
    rintro i ⟨k,m⟩
    induction k generalizing i with
    | zero => exact ⟨h.cyclic m.1,m.2⟩
    | succ k ih =>
      rcases m with u|⟨_,j,u,_⟩
      · exact ih _ u
      rcases Arena.active_mono u ih with l|⟨_,_,p,_⟩
      · exact (no _ l).elim
      exact (h.no_pair p).elim
  apply h.unheated
  intro i m
  rcases Arena.active_mono m sub with l|⟨_,_,p,_⟩
  · exact no _ l
  exact h.no_pair p
end Division
namespace Fixed
variable (t : F.Fixed C)
include t
theorem live_big (z : F.Z a) (e : F.N.length < F.q + card (F.part C a)) :
    ∃ x, F.ports C (F.part C a) x := by
  have h := t.split z
  suffices h.Live (F.part C a) by unfold Division.Live at this; rw [h.seed_eq] at this; exact this
  apply byContradiction
  intro no
  have := h.dormant (fun _ => Iff.rfl) h.apart h.one no
  have := h.split_count; have := t.count; omega

theorem large (z : F.Z a) (maxi : ∀ b, F.Z b → card (F.part C b) ≤ card (F.part C a)) :
    2 ≤ card (F.part C a) := by
  apply Nat.le_of_not_gt
  intro lt
  have one : ∀ i, F.Z i → card (F.part C i)=1 := by
    intro i m
    have := at_least (A:=F.part C i) (x:=i) (refl m)
    have := maxi _ m; omega
  have p := F.many
  obtain ⟨x,y,ne,⟨u,i,mi,g⟩,⟨v,j,mj,k⟩,s⟩ := t.many_ports z
  let U := F.part C i
  have h := t.split mi
  have ji : U j := byContradiction (fun o => ne (h.ports_sep ⟨u,_,refl mi,g⟩ ⟨v,j,⟨mj,o⟩,k⟩ s))
  obtain ⟨b,mb⟩ := h.two
  let W := F.part C b
  have w := t.split mb.1
  have dis : Apart U W := fun _ m l => mb.2 (trans m (inverse mb.1 l))
  have su : card U=1 := one _ mi
  have sw : card W=1 := one _ mb.1
  have size : card (union U W)=2 := by
    have e : card (union U W) = _ := card_union dis
    omega
  have ex : ∃ j, F.rest (union U W) j := by
    apply byContradiction
    intro no
    have le := card_mono (A:=(F.net C).Z) (B:=union U W)
      (fun j m => byContradiction (fun k => no ⟨_,m,k⟩))
    rw [Net.zcard] at le
    change 2*F.N.length ≤ _ at le; omega
  have d := t.divide (A:=union U W) (fun _ m => m.elim (h.left _) (w.left _))
    ⟨i,.inl (refl mi)⟩ ex (fun _ _ m l => m.imp (fun k => trans k l) (fun k => trans k l))
  have sep : Separated F.G F.M C (F.ports C U) (F.ports C W) := by
    rintro _ _ l ⟨c,b',m,e⟩ q
    exact h.ports_sep l ⟨c,_,⟨w.left _ m,fun r => dis _ r m⟩,e⟩ q
  have eq : F.ports C (union U W) = union (F.ports C U) (F.ports C W) := by
    funext j; apply propext
    constructor
    · rintro ⟨c,y,l|l,e⟩
      · exact .inl ⟨c,_,l,e⟩
      exact .inr ⟨c,_,l,e⟩
    rintro (⟨c,_,l,e⟩|⟨c,_,l,e⟩)
    · exact ⟨c,_,.inl l,e⟩
    exact ⟨c,_,.inr l,e⟩
  have flat := d.flat (by
    rw [eq]; exact inner_union t.toTop sep (h.no_inner (by change card U < _; omega))
      (w.no_inner (by change card W < _; omega)))
  have count := d.rim_count (by
    unfold Division.Live; rw [d.seed_eq]; exact ⟨x,u,i,.inl (refl mi),g⟩) (by omega)
  rw [flat,eq] at count
  have big := t.heavy z maxi
  have cnt := w.contact_count (by change card W < _; omega)
    (t.live_big mb.1 (by rw [one _ mb.1]; rw [one _ z] at big; omega))
  change card (F.ports C W) + F.N.length = F.q + card W at cnt
  have ax : F.ports C U x := ⟨u,_,refl mi,g⟩
  have ay : F.ports C U y := ⟨v,_,ji,k⟩
  have nx : ¬ F.ports C W x := fun k => ne (sep _ _ ay k (seg_sym t.cy s)).symm
  have ny : ¬ F.ports C W y := fun k => ne (sep _ _ ax k s)
  let R := fun i => F.ports C W i ∨ i=x
  have l := card_strict (A:=F.ports C W) (B:=R) (fun _ m => .inl m) (.inr rfl) nx
  have r := card_strict (A:=R) (B:=union (F.ports C U) (F.ports C W))
    (fun _ m => m.elim Or.inr (fun e => .inl (e.symm ▸ ax))) (.inl ay)
    (fun m => m.elim ny (Ne.symm ne))
  omega
end Fixed
end LW.Multi.Context
