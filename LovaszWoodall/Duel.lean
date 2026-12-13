import LovaszWoodall.Bipartite
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

def Quiet (F : Context n) (C : Trace n) (A : Region n) :=
  ∀ i j, A i → A j → i ≠ j → ¬ (F.net C).Jump i j

structure Duel (F : Context n) (C : Trace n) (A : Region n) : Prop extends F.Division C A (F.rest A) where
  fixed : F.Fixed C
  sz : card A = F.N.length
  ia : F.Quiet C A
  ib : F.Quiet C (F.rest A)

theorem Fixed.quiet (t : F.Fixed C) (s : card (F.part C a)=F.N.length) :
    F.Quiet C (F.rest (F.part C a)) := by
  have sub : ∀ i, F.rest (F.part C a) i → F.mates C (F.part C a) i := by
    intro i m
    obtain ⟨j,e⟩ := (Net.node (H:=F.net C)).mpr m.1
    exact ⟨_,(((F.net C).twin_size a).2 s _ _ e).resolve_left m.2,Net.dsym (H:=F.net C) e⟩
  exact fun _ _ m k => independent (sub _ m) (sub _ k)

theorem Fixed.duel (t : F.Fixed C) : ∃ A, F.Duel C A := by
  obtain ⟨f,m⟩ := List.exists_mem_of_length_pos (show 0<F.N.length by have := F.many; omega)
  obtain ⟨a,z,maxi⟩ := t.max_part (x:=f.1) ⟨_,m,.inl rfl⟩
  obtain ⟨b,v,e,p⟩ := t.bipartite z maxi
  have h := t.split z
  have q := h.split_count; rw [e,p] at q
  have r := t.quiet (a:=b) (by omega)
  have sub : ∀ i, F.part C a i → F.rest (F.part C b) i :=
    fun _ u => ⟨Fixed.part_sub u,fun w => h.apart _ u (e.symm ▸ w)⟩
  exact ⟨_,h,t,p,fun _ _ l k => r _ _ (sub _ l) (sub _ k),t.quiet p⟩

def twin (F : Context n) (C : Trace n) (U : Region n) (x : V n) :=
  ∃ i j, i ≠ j ∧ U i ∧ U j ∧ OnSegment F.G F.M C x i ∧ OnSegment F.G F.M C x j
def shared (F : Context n) (C : Trace n) (U W : Region n) (x : V n) :=
  ∃ i, OnSegment F.G F.M C x i ∧ U i ∧ W i
structure Picture (F : Context n) (C : Trace n) (U W : Region n) : Prop where
  t : F.Top C
  sep : Separated F.G F.M C U W
  left : ∀ i, U i → C.v i
  right : ∀ i, W i → C.v i
  lsize : card U=F.q
  rsize : card W=F.q
  rich : ∀ i, C.v i → F.twin C U i ∨ F.twin C W i ∨ F.shared C U W i
  some : ∃ i, F.twin C U i ∨ F.twin C W i

namespace Duel
variable (d : F.Duel C A)
include d
theorem sizeB : card (F.rest A)=F.N.length := by have := d.split_count; have := d.sz; omega
theorem liveA : d.Live A := by
  apply byContradiction
  intro no
  have := d.dormant (fun _ => Iff.rfl) d.apart d.one no
  have := d.sizeB; have := d.top.count; have := d.top.pos; omega
theorem liveB : d.Live (F.rest A) := d.live_rest (Nat.le_of_eq d.sz)
noncomputable abbrev R (d : F.Duel C A) := d.rim A
noncomputable abbrev S (d : F.Duel C A) := d.rim (F.rest A)
theorem rich (c : C.v i) : F.twin C d.R i ∨ F.twin C d.S i ∨ F.shared C d.R d.S i := by
  obtain ⟨L,len,s,_⟩ := d.top.rows
  obtain ⟨r,m,v⟩ := s i c
  have w := (d.tight d.liveA d.liveB L len s).each r.P.v
    (List.mem_append_left _ (List.mem_map.mpr ⟨r,m,rfl⟩))
  change cost d.R _ + cost d.S _ = 2 at w
  unfold cost at w
  by_cases a : 2 ≤ card (both d.R r.P.v)
  · obtain ⟨_,_,e,⟨l,u⟩,k,t⟩ := Multi.two a
    exact .inl ⟨_,_,e,l,k,r.seg d.top.cy v u,r.seg d.top.cy v t⟩
  by_cases b : 2 ≤ card (both d.S r.P.v)
  · obtain ⟨_,_,e,⟨l,u⟩,k,t⟩ := Multi.two b
    exact .inr (.inl ⟨_,_,e,l,k,r.seg d.top.cy v u,r.seg d.top.cy v t⟩)
  obtain ⟨x,l,u⟩ := positive (A:=both d.R r.P.v) (by omega)
  obtain ⟨y,k,t⟩ := positive (A:=both d.S r.P.v) (by omega)
  have e := d.separation _ _ l.1 k.1 (.inl (r.seg d.top.cy u t))
  subst y
  exact .inr (.inr ⟨_,r.seg d.top.cy v u,l,k⟩)

theorem picture : F.Picture C d.R d.S := by
  obtain ⟨L,len,s,_⟩ := d.top.rows
  have w := d.tight d.liveA d.liveB L len s
  have p := w.left; have q := w.right
  have := d.sz; have := d.sizeB; have := d.top.count
  refine ⟨d.top,fun _ _ m k u => d.separation _ _ m.1 k.1 (.inl u),
    fun _ m => d.cyclic (d.mark_base m.1),fun _ m => d.cyclic (d.mark_base m.1),
    ?_,?_,fun _ => d.rich,?_⟩
  · change card (d.rim A)=_; omega
  · change card (d.rim (F.rest A))=_; omega
  obtain ⟨a,ma⟩ := d.one
  obtain ⟨x,y,ne,⟨u,i,mi,g⟩,⟨v,j,mj,k⟩,e⟩ := d.fixed.many_ports (d.left _ ma)
  refine ⟨x,?_⟩
  rcases d.rich u with l|r|⟨z,o,l,r⟩
  · exact .inl l
  · exact .inr r
  have aux : ∀ i, F.ports C F.Z i → OnSegment F.G F.M C i z → i=z := by
    rintro i ⟨c,j,b,h⟩ t
    rcases d.allZ b with b|b
    · exact d.separation _ _ (d.marked ⟨c,_,b,h⟩) r.1 (.inl t)
    exact (d.separation _ _ l.1 (d.marked ⟨c,_,b,h⟩) (.inl (seg_sym d.top.cy t))).symm
  exact (ne ((aux _ ⟨u,_,mi,g⟩ o).trans (aux _ ⟨v,_,mj,k⟩ (segment_chain d.top.cy e o)).symm)).elim
end Duel
end LW.Multi.Context
