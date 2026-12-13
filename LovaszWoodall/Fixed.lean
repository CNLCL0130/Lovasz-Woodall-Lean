import LovaszWoodall.Bad
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

structure Fixed (F : Context n) (C : Trace n) : Prop extends F.Top C where
  low : ∀ P, F.Top P → card ((F.net C).fringe F.Z) ≤ card ((F.net P).fringe F.Z)
def part (F : Context n) (C : Trace n) (a : V n) := (F.pool C).twins a
def rest (F : Context n) (A : Region n) := fun i => F.Z i ∧ ¬ A i
def ports (F : Context n) (C : Trace n) (A : Region n) := fun i => C.v i ∧ F.Reaches C A i

namespace Fixed
variable (t : F.Fixed C)
include t
theorem cross (u : F.Z a) (v : F.Z b) (o : ¬ F.part C a b) : (F.pool C).adj a b :=
  (multipartite t.toTop (Net.node.mpr u) (Net.node.mpr v)).resolve_right o

theorem divide (left : ∀ i, A i → F.Z i)
    (one : ∃ i, A i) (two : ∃ i, F.rest A i)
    (full : ∀ i j, A i → F.part C i j → A j) : F.Division C A (F.rest A) := by
  have z : ∀ i, F.Z i → union A (F.rest A) i := fun i m => or_iff_not_imp_left.mpr (fun k => ⟨m,k⟩)
  have h : F.Linked C A (F.rest A) := by
    refine ⟨t.toTop,left,fun _ m => m.1,fun _ m k => k.2 m,?_⟩
    intro i j u v
    obtain ⟨R,p⟩ := t.cross (left i u) v.1 (fun k => v.2 (full _ _ u k))
    refine ⟨_,p,?_⟩
    intro x m
    obtain ⟨_,d,_⟩ := p.mate m
    exact z _ (Net.dz (H:=F.net C) d)
  refine ⟨h,one,two,fun _ _ _ e => z _ (Net.dz (Net.dsym e)),fun _ _ _ k _ => z _ k,?_⟩
  intro i j u v s
  apply byContradiction
  intro ne
  obtain ⟨P,g⟩ := h.change s ne u v
  exact Nat.not_le_of_gt (g.smaller left z) (t.low _ g.top)

omit t in
theorem part_sub (m : F.part C a i) : F.Z i := Net.node.mp m.1
omit t in
theorem refl (m : F.Z a) : F.part C a a := self (Net.node.mpr m)
omit t in
theorem trans (m : F.part C a i) (l : F.part C i j) : F.part C a j :=
  ⟨l.1,fun z => (l.2 z).trans (m.2 z)⟩
omit t in
theorem inverse (z : F.Z a) (m : F.part C a i) : F.part C i a :=
  ⟨Net.node.mpr z,fun j => (m.2 j).symm⟩

theorem split (m : F.Z a) : F.Division C (F.part C a) (F.rest (F.part C a)) := by
  obtain ⟨b,e⟩ := (Net.node (H:=F.net C)).mpr m
  exact t.divide (fun _ => part_sub) ⟨_,refl m⟩
    ⟨_,Net.dz (Net.dsym (H:=F.net C) e),fun k => exclusive k (edge e)⟩ (fun _ _ => trans)
end Fixed
namespace Division
variable (h : F.Division C A (F.rest A))
include h
theorem allZ (m : F.Z x) : union A (F.rest A) x := or_iff_not_imp_left.mpr (fun k => ⟨m,k⟩)
theorem none : h.extra=[] := by
  cases e : h.extra with
  | nil => rfl
  | cons f L =>
    have m : f ∈ h.extra := by simp [e]
    exact ((h.extra_off m).1 (h.allZ ⟨_,(h.extra_mem.mp m).1,.inl rfl⟩)).elim
theorem cyclic (v : h.arena.base i) : C.v i :=
  (h.base.mp v).1.resolve_right (fun k => (h.base.mp v).2 (h.allZ k))
theorem seed_eq : h.seed U = F.ports C U := by
  funext i; exact propext ⟨fun m => ⟨h.cyclic m.1,m.2⟩,fun m => ⟨.inl m.1,m.2⟩⟩
theorem split_count : card A + card (F.rest A) = 2*F.N.length := by
  have b := h.budget; rw [h.none,List.length_nil] at b
  have := h.top.count
  omega
theorem live_rest (le : card A ≤ F.N.length) : h.Live (F.rest A) := by
  apply byContradiction
  intro no
  have := h.dormant (U:=F.rest A) (W:=A) (fun _ => or_comm) h.apart.symm h.two no
  have := h.top.pos; have := h.top.count; omega
theorem rim_count (a : h.Live A) (le : card A ≤ F.N.length) :
    card (h.rim A) + F.N.length = F.q + card A := by
  obtain ⟨L,len,s,_⟩ := h.top.rows
  have := (h.tight a (h.live_rest le) L len s).left
  have := h.split_count
  have := h.top.count; omega

theorem no_pair (m : h.arena.pair x y) : False := by
  obtain ⟨f,v,_⟩ := m
  change f ∈ h.extra at v; simp [h.none] at v

theorem no_mid (a : h.Live A) (lt : card A < F.N.length) (m : h.middle A x) : False := by
  obtain ⟨b,v⟩ := h.two
  have cyc : ∀ i, h.middle A i → C.v i := fun _ k => h.cyclic (Arena.active_base k)
  have deg : F.M.length ≤ (enum A ++ enum (h.rim A)).length := by
    apply Net.cut (H:=F.net C) F.h.conn _ m _ _ (fun k => h.top.off _ (cyc _ k) v.1)
      (fun i k => h.inside_iff.mp (.inl (cyc i k))) (h.inside_iff.mp (.inr v.1))
    · intro i j u w e off
      simp only [List.mem_append,mem,not_or] at off
      rcases h.inside_iff.mpr w with c|z
      · have k := h.close_jump (fun _ k => k) h.separation u (.inl c) (Net.sym e)
        exact byContradiction (fun l => off.2 ⟨k,l⟩)
      exact ((Arena.clear h.separation u).1 ⟨0,Arena.active_base u,j,⟨z,off.1⟩,e⟩).elim
    · simp only [List.mem_append,mem,not_or]
      exact ⟨fun k => h.top.off _ (cyc _ m) (h.left _ k),fun k => k.2 m⟩
    simp only [List.mem_append,mem,not_or]
    exact ⟨v.2,fun k => h.top.off _ (h.cyclic (h.mark_base k.1)) v.1⟩
  rw [List.length_append] at deg
  change F.M.length ≤ card A + card (h.rim A) at deg
  have := h.rim_count a (Nat.le_of_lt lt)
  have := h.top.count; omega
end Division
end LW.Multi.Context
