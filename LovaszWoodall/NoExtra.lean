import LovaszWoodall.Pieces
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
namespace Division
variable (h : F.Division C A B)
include h

variable {L : List (Row F.G F.M C)}
theorem piece_unit (m : U ∈ h.pieces L) (u : U x) (v : U y) (ne : x ≠ y) :
    h.arena.unit x y := by
  rcases List.mem_append.mp m with k|k <;> obtain ⟨t,w,rfl⟩ := List.mem_map.mp k
  · exact .inl (t.seg h.top.cy u v)
  refine .inr ⟨_,w,?_⟩
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | contradiction | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem twin_pair (t : h.Tight L) (m : f ∈ h.extra) :
    ∃ x z, h.arena.pair x z ∧ h.marks A x ∧ h.marks B x ∧ ¬ h.marks A z ∧ ¬ h.marks B z := by
  have e := t.each (EndOf f) (List.mem_append_right _ (List.mem_map.mpr ⟨f,m,rfl⟩))
  have a := h.pair_cap (U:=A) m
  have b := h.pair_cap (U:=B) m
  unfold cost at *
  obtain ⟨x,l,u⟩ := positive (A:=both (h.rim A) (EndOf f)) (by omega)
  obtain ⟨y,r,v⟩ := positive (A:=both (h.rim B) (EndOf f)) (by omega)
  have eq : x=y := by
    apply byContradiction
    intro ne
    exact ne (h.separation _ _ l.1 r.1 (h.piece_unit (L:=L) (U:=EndOf f)
      (List.mem_append_right _ (List.mem_map.mpr ⟨f,m,rfl⟩)) u v ne))
  subst y
  have ex : ∃ z, h.arena.pair x z := by
    rcases u with rfl|rfl
    · exact ⟨_,_,m,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,m,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨z,p⟩ := ex
  exact ⟨_,_,p,l.1,r.1,fun k => l.2 (.inr ⟨l.1,_,p,k⟩),fun k => r.2 (.inr ⟨r.1,_,p,k⟩)⟩

theorem no_extra (a : h.Live A) (b : h.Live B) (m : f ∈ h.extra) : False := by
  obtain ⟨L,len,s,_⟩ := h.top.rows
  have t := h.tight a b L len s
  obtain ⟨x,z,p,l,r,na,nb⟩ := h.twin_pair t m
  have v : h.arena.base z := .inr ⟨_,Arena.pair_sym p⟩
  have ban : ∀ i, union A B i → ¬ (F.net C).Jump z i := by
    rintro i (u|u) j
    · exact na ⟨0,v,_,u,j⟩
    exact nb ⟨0,v,_,u,j⟩
  let D := fun i => F.inside C i ∧ (F.net C).Jump z i ∧ i ≠ z
  have sub : ∀ i, D i → h.arena.base i :=
    fun _ d => h.base.mpr ⟨d.1,fun k => ban _ k d.2.1⟩
  have jump : ∀ i, D i → h.arena.Jump z i := by
    rintro i ⟨_,e|⟨w,u,k⟩,_⟩
    · exact .inl e
    have o : ¬ (F.net C).fringe (union A B) w := by
      rintro ⟨_,g,d⟩
      exact ban _ g (.inr ⟨_,u,d⟩)
    exact .inr ⟨_,h.lift_touch u o,h.lift_touch k o⟩
  have unique : ∀ i, D i → ∀ j, h.arena.unit i j → h.marks A j ∨ h.marks B j → i=j := by
    intro i d j u w
    by_cases e : i=x
    · subst i
      exact w.elim (fun k => (h.separation _ _ k r (Arena.unit_sym u)).symm)
        (fun k => h.separation _ _ l k u)
    apply byContradiction
    intro ne
    exact Arena.second h.no_found h.seed_cyc h.initial p na nb _ e d.2.2 (jump _ d) u (Ne.symm ne)
      (w.elim (fun k => .inr ⟨r,k⟩) (fun k => .inl ⟨l,k⟩))
  have le := single_cap (A:=D) (h.pieces L) (by
    intro U mu
    have e := t.each _ mu
    unfold cost at e
    have ex : ∃ j, U j ∧ (h.marks A j ∨ h.marks B j) := by
      by_cases k : 1 ≤ card (both (h.rim A) U)
      · obtain ⟨_,w,o⟩ := positive k
        exact ⟨_,o,.inl w.1⟩
      obtain ⟨_,w,o⟩ := positive (A:=both (h.rim B) U) (by omega)
      exact ⟨_,o,.inr w.1⟩
    obtain ⟨j,u,w⟩ := ex
    apply tiny (x:=j)
    rintro i ⟨d,o⟩
    exact byContradiction (fun ne => ne (unique i d j (h.piece_unit mu o u ne) w)))
  have lo := tally_le (A:=D) (h.pieces L) (fun _ d => h.cover L s (sub _ d))
  obtain ⟨i,ai⟩ := h.one
  have zi : z ≠ i := fun e => (h.base.mp v).2 (.inl (e.symm ▸ ai))
  have deg : F.M.length ≤ card D := by
    apply Net.cut (H:=F.net C) (A:=fun j => j=z) F.h.conn (enum D) (a:=z) (b:=i) rfl
      (fun k => (mem.mp k).2.2 rfl) (fun k => ban i (.inl ai) (mem.mp k).2.1) (Ne.symm zi)
      (by rintro _ rfl; exact h.inside_iff.mp (h.base.mp v).1) (h.inside_iff.mp (.inr (h.left i ai)))
    rintro _ j rfl w k o
    exact byContradiction (fun ne => o (mem.mpr ⟨h.inside_iff.mpr w,k,ne⟩))
  have e : (h.pieces L).length = F.q+h.extra.length := by simp [pieces,len,h.top.score_eq]
  have := h.budget
  have := at_least ai
  omega
end Division
end LW.Multi.Context
