import LovaszWoodall.ExtraClosure
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
namespace Division
variable (h : F.Division C A B)
include h

omit h in
theorem row_ne (L : List (Row F.G F.M C)) (nd : (ends L).Nodup)
    (r : Row F.G F.M C) (m : r ∈ L) : r.a ≠ r.b := by
  induction L with
  | nil => simp at m
  | cons t L ih =>
    change (t.a::t.b::ends L).Nodup at nd
    obtain ⟨n,k⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|z
    · exact fun e => n (List.mem_cons.mpr (.inl e))
    exact ih (List.nodup_cons.mp k).2 z

theorem other (m : h.arena.base x) : ∃ y, h.arena.base y ∧ h.arena.unit x y ∧ x ≠ y := by
  rcases m with c|⟨y,p⟩
  · obtain ⟨L,_,s,t⟩ := h.top.rows
    obtain ⟨r,m,v⟩ := s _ c
    have ne := row_ne (F:=F) L (t.nodup_iff.mp (pairs_nd (filter_mat F.h.mat _))) r m
    by_cases e : x=r.a
    · exact ⟨_,.inl (r.inside _ r.p.ends.2),.inl (r.seg h.top.cy v r.p.ends.2),e.symm ▸ ne⟩
    exact ⟨_,.inl (r.inside _ r.p.ends.1),.inl (r.seg h.top.cy v r.p.ends.1),e⟩
  exact ⟨_,.inr ⟨_,Arena.pair_sym p⟩,.inr p,fun e => F.G.ir _ (e ▸ Arena.pair_adj p)⟩

theorem gap (s : h.arena.sep (h.marks U) (h.marks W)) (m : h.marks W x) :
    ∃ y, h.arena.base y ∧ ¬ h.marks U y ∧ ¬ h.middle U y := by
  obtain ⟨y,v,u,ne⟩ := h.other (h.mark_base m)
  exact ⟨_,v,fun k => ne (s _ _ k m (Arena.unit_sym u)).symm,
    fun k => (Arena.clear s k).2 _ (Arena.unit_sym u) m⟩

def Live (h : F.Division C A B) (U : Region n) := ∃ x, h.seed U x

theorem lower (eq : ∀ i, union A B i ↔ U i ∨ W i)
    (ap : Apart U W) (u : ∃ a, U a) (live : h.Live W)
    (s : h.arena.sep (h.marks U) (h.marks W)) :
    F.M.length ≤ card W + card (h.rim U) := by
  obtain ⟨a,ua⟩ := u
  obtain ⟨x,m⟩ := live
  obtain ⟨b,v,l,r⟩ := h.gap s (x:=x) ⟨0,m⟩
  have az : ∀ i, U i → union A B i := fun i t => (eq i).mpr (.inl t)
  have sub : ∀ i, union U (h.middle U) i → ¬ (F.net C).Out i :=
    fun i t => h.inside_iff.mp (t.elim (fun k => .inr (h.zone (az _ k)))
      (fun k => (h.base.mp (Arena.active_base k)).1))
  let L := enum W ++ enum (h.rim U)
  have avoid : ∀ i, i ∉ L ↔ ¬ W i ∧ ¬ h.rim U i := by
    intro i; simp [L,mem]
  have st : a ∉ L := (avoid a).mpr ⟨ap _ ua,fun k => (h.base.mp (h.mark_base k.1)).2 (az _ ua)⟩
  have en : b ∉ L := (avoid b).mpr ⟨fun k => (h.base.mp v).2 ((eq b).mpr (.inr k)),fun k => l k.1⟩
  have no : ¬ union U (h.middle U) b := fun t => t.elim (fun k => (h.base.mp v).2 (az _ k)) r
  suffices F.M.length ≤ L.length by simpa [L,card] using this
  apply Net.cut (H:=F.net C) F.h.conn L (.inl ua) st en no sub (h.inside_iff.mp (h.base.mp v).1)
  intro i j t w k off
  obtain ⟨nw,nr⟩ := (avoid j).mp off
  by_cases z : union A B j
  · exact .inl (((eq _).mp z).resolve_right nw)
  have base := h.base.mpr ⟨h.inside_iff.mpr w,z⟩
  have mj : h.marks U j := t.elim (fun e => ⟨0,base,_,e,Net.sym k⟩)
    (fun e => h.close_jump (fun i => (eq i).mp) s e base (Net.sym k))
  exact .inr (byContradiction (fun e => nr ⟨mj,e⟩))

theorem dormant (eq : ∀ i, union A B i ↔ U i ∨ W i)
    (ap : Apart U W) (u : ∃ a, U a) (no : ¬ h.Live U) : F.M.length ≤ card W := by
  obtain ⟨a,m⟩ := u
  obtain ⟨f,_,e⟩ := h.top.used
  obtain ⟨P,p,t⟩ := openEdge h.top.cy e
  have c : C.v f.1 := by rw [t]; exact p.ends.1
  have n := h.outside c
  apply Net.cut (H:=F.net C) F.h.conn (enum W) m (fun k => ap _ m (mem.mp k))
    (fun k => n ((eq _).mpr (.inr (mem.mp k)))) (fun k => n ((eq _).mpr (.inl k)))
    (fun i k => h.inside_iff.mp (.inr (h.zone ((eq _).mpr (.inl k))))) (h.inside_iff.mp (.inl c))
  intro i j l r k off
  by_cases z : union A B j
  · exact ((eq _).mp z).resolve_right (fun w => off (mem.mpr w))
  exact (no ⟨_,h.base.mpr ⟨h.inside_iff.mpr r,z⟩,_,l,Net.sym k⟩).elim
end Division
end LW.Multi.Context
