import LovaszWoodall.Tally
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
namespace Division
variable (h : F.Division C A B)
include h

noncomputable def pieces (h : F.Division C A B) (L : List (Row F.G F.M C)) :=
  L.map (fun r => r.P.v) ++ h.extra.map EndOf

theorem cover (L : List (Row F.G F.M C)) (s : ∀ i, C.v i → ∃ r ∈ L, r.P.v i)
    (m : h.arena.base x) : ∃ U ∈ h.pieces L, U x := by
  obtain ⟨v,k⟩ := h.base.mp m
  rcases v with c|z
  · obtain ⟨r,l,p⟩ := s _ c
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨r,l,rfl⟩),p⟩
  obtain ⟨f,l,o⟩ := h.extra_vertex.mpr ⟨z,k⟩
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨f,l,rfl⟩),o⟩

theorem row_cap (r : Row F.G F.M C) : cost (h.rim U) r.P.v ≤ 2 := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨x,dx,m⟩ := positive (A:=both (h.rim U) r.P.v) (by unfold cost at lt; omega)
  obtain ⟨i,T,t,hi,vi,e,u,s⟩ := clip r.p m dx
  obtain ⟨j,Q,q,hj,vj,l,w,d⟩ := clip (reversePath t) vi hi
  apply Nat.not_le_of_gt lt
  apply small (x:=i) (y:=j)
  rintro z ⟨hz,vz⟩
  by_cases zi : z=i
  · exact .inl zi
  right
  apply byContradiction
  intro zj
  obtain ⟨b,c,ne,h',k⟩ := internal q (d _ (s _ vz hz) hz) zj zi
  have st : ∀ f, Q.e f → Street F.M C f := fun f g => r.street _ (e _ (l _ g))
  exact hz.2 (.inl ⟨b,c,ne,⟨_,_,_,hj.1,hi.1,q,st,h'⟩,⟨_,_,_,hj.1,hi.1,q,st,k⟩⟩)

theorem pair_cap (m : f ∈ h.extra) : cost (h.rim U) (EndOf f) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨x,y,ne,⟨l,u⟩,r,v⟩ := Multi.two (A:=both (h.rim U) (EndOf f)) lt
  apply l.2
  right
  refine ⟨l.1,y,⟨_,m,?_⟩,r.1⟩
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | contradiction | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem joint (r : Row F.G F.M C) : cost (h.rim A) r.P.v + cost (h.rim B) r.P.v ≤ 2 := by
  have la := h.row_cap (U:=A) r
  have lb := h.row_cap (U:=B) r
  by_cases a : cost (h.rim A) r.P.v = 0
  · omega
  by_cases b : cost (h.rim B) r.P.v = 0
  · omega
  unfold cost at *
  obtain ⟨x,l,u⟩ := positive (A:=both (h.rim A) r.P.v) (by omega)
  obtain ⟨y,k,v⟩ := positive (A:=both (h.rim B) r.P.v) (by omega)
  have a' := tiny (A:=both (h.rim A) r.P.v) (x:=y)
    (fun _ t => h.separation _ _ t.1.1 k.1 (.inl (r.seg h.top.cy t.2 v)))
  have b' := tiny (A:=both (h.rim B) r.P.v) (x:=x)
    (fun _ t => (h.separation _ _ l.1 t.1.1 (.inl (r.seg h.top.cy u t.2))).symm)
  omega

structure Tight (h : F.Division C A B) (L : List (Row F.G F.M C)) : Prop where
  left : card B + card (h.rim A) = F.M.length
  right : card A + card (h.rim B) = F.M.length
  sumA : card (h.rim A) = tally (h.rim A) (h.pieces L)
  sumB : card (h.rim B) = tally (h.rim B) (h.pieces L)
  each : ∀ U ∈ h.pieces L, cost (h.rim A) U + cost (h.rim B) U = 2

theorem tight (a : h.Live A) (b : h.Live B)
    (L : List (Row F.G F.M C)) (len : L.length = score C F.M)
    (s : ∀ i, C.v i → ∃ r ∈ L, r.P.v i) : h.Tight L := by
  have l := h.lower (fun _ => Iff.rfl) h.apart h.one b h.separation
  have r := h.lower (U:=B) (W:=A) (fun _ => or_comm) (fun i m k => h.apart i k m)
    h.two a (Arena.sep_sym h.separation)
  have ta := tally_le (A:=h.rim A) (h.pieces L) (fun _ m => h.cover L s (h.mark_base m.1))
  have tb := tally_le (A:=h.rim B) (h.pieces L) (fun _ m => h.cover L s (h.mark_base m.1))
  have e : (h.pieces L).length = F.q+h.extra.length := by simp [pieces,len,h.top.score_eq]
  obtain ⟨le,eq⟩ := cap (A:=h.rim A) (B:=h.rim B) (h.pieces L) 2 (by
    intro U m
    rcases List.mem_append.mp m with k|k <;> obtain ⟨t,v,rfl⟩ := List.mem_map.mp k
    · exact h.joint t
    have := h.pair_cap (U:=A) v
    have := h.pair_cap (U:=B) v
    omega)
  have := h.budget
  exact ⟨by omega,by omega,by omega,by omega,eq (by omega)⟩
end Division
end LW.Multi.Context
