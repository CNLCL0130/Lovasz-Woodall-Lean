import LovaszWoodall.Territory
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool
namespace Duel
variable (d : F.Duel C A)
include d

theorem classify (m : d.marks U i) : d.land U i ∨ d.rim U i := by
  by_cases k : d.middle U i
  · exact .inl (.inl k)
  exact .inr ⟨m,k⟩

structure Face (d : F.Duel C A) (U W : Region n) : Prop where
  part : ∀ i, union A (F.rest A) i ↔ U i ∨ W i
  ap : Apart U W
  quiet : F.Quiet C U
  mix : ∀ i j z, U i → W j → (F.net C).Touch z i → (F.net C).Touch z j → False
  sep : d.arena.sep (d.marks U) (d.marks W)
  su : card U = F.N.length
  sw : card W = F.N.length
  rim : card (d.rim U)=F.q

theorem forward : d.Face A (F.rest A) :=
  ⟨fun _ => Iff.rfl,d.apart,d.ia,fun _ _ _ => d.no_mixed,d.separation,d.sz,d.sizeB,d.picture.lsize⟩
theorem backward : d.Face (F.rest A) A :=
  ⟨fun _ => or_comm,d.apart.symm,d.ib,fun _ _ _ m k l r => d.no_mixed k m r l,
    Arena.sep_sym d.separation,d.sizeB,d.sz,d.picture.rsize⟩

variable {d} (h : d.Face U W)
include h
theorem Face.loc (m : d.land U x) (e : F.G.adj x y) : U y ∨ d.rim U y ∨ d.land U y := by
  by_cases out : (F.net C).Out y
  · right; right; right
    rcases m with k|⟨a,u,t⟩
    · exact ⟨_,.inr k,Net.touch_near out (F.G.sym e)⟩
    exact ⟨_,u,Net.touch_extend t out (F.G.sym e)⟩
  by_cases u : U y
  · exact .inl u
  right
  have source : ∃ a, union U (d.middle U) a ∧ (F.net C).Jump y a ∧ (U a → ¬ W y) := by
    rcases m with k|⟨a,v,t⟩
    · exact ⟨_,.inr k,.inl (F.G.sym e),fun l =>
        (d.land_out (U:=U) (.inl k) (d.zone ((h.part _).mpr (.inl l)))).elim⟩
    have r := Net.touch_near (H:=F.net C) t.1 e
    exact ⟨_,v,.inr ⟨_,r,t⟩,fun l w => h.mix _ _ _ l w t r⟩
  obtain ⟨a,v,k,n⟩ := source
  rcases d.inside_iff.mpr out with c|z
  · apply Or.symm
    apply d.classify
    rcases v with p|p
    · exact ⟨0,.inl c,_,p,k⟩
    exact d.close_jump (fun i => (h.part i).mp) h.sep p (.inl c) k
  have w := ((h.part _).mp (d.allZ z)).resolve_left u
  rcases v with p|p
  · exact (n p w).elim
  exact ((Arena.clear h.sep p).1 ⟨0,Arena.active_base p,_,w,Net.sym k⟩).elim

theorem Face.near (m : U x) (e : F.G.adj x y) : d.land U y ∨ d.rim U y ∨ W y := by
  by_cases z : F.Z y
  · exact .inr (.inr (((h.part _).mp (d.allZ z)).resolve_left (fun k =>
      h.quiet _ _ m k (fun g => F.G.ir _ (g ▸ e)) (.inl e))))
  by_cases c : C.v y
  · exact (d.classify (U:=U) (i:=y) ⟨0,.inl c,_,m,.inl (F.G.sym e)⟩).imp_right Or.inl
  exact .inl (.inr ⟨_,.inl m,Net.touch_near (H:=F.net C) ⟨c,z⟩ (F.G.sym e)⟩)

noncomputable def Face.side (h : d.Face U W) (m : U x) : Side44 F.G F.M F.Z x where
  X := enum (d.land U)
  F := enum (d.rim U)
  Y := enum W
  size := by
    change card (d.rim U)+card W ≤ _
    rw [h.rim,h.sw,Nat.add_comm,d.top.count]
    exact Nat.le_refl _
  nd := nd _
  src := d.zone ((h.part _).mpr (.inl m))
  other := fun k => h.ap _ m (mem.mp k)
  inside := fun _ k => d.zone ((h.part _).mpr (.inr (mem.mp k)))
  out := fun _ k => d.land_out (mem.mp k)
  outer := fun _ k => d.top.off _ (d.cyclic (d.mark_base (mem.mp k).1))
  free := fun _ k => ⟨fun w => (d.land_free (U:=U) k).1 (mem.mp w),
    fun w => (d.land_free (U:=U) k).2 (mem.mp w)⟩
  dis := fun _ k w => d.rim_off (mem.mp k) (mem.mp w)
  U := enum U
  budget := by
    change card U + card (d.rim U) ≤ _
    rw [h.su,h.rim,d.top.count]
    exact Nat.le_refl _
  member := mem.mpr m
  zone := fun _ k => d.zone ((h.part _).mpr (.inl (mem.mp k)))
  loc := by simp only [mem]; exact fun _ k _ => h.loc k
  near := by simp only [mem]; exact fun _ => h.near m
end Duel
end LW.Multi.Context
