import LovaszWoodall.Mixed
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool
namespace Duel
variable (d : F.Duel C A)
include d

theorem free_mid (m : Inner F.G F.M C U x) (e : C.e (x,y)) : Free F.M x y := by
  obtain ⟨i,j,ne,l,r⟩ := m
  obtain ⟨P,p,eq⟩ := openEdge d.top.cy e
  change Path F.G.adj x y P at p
  change C=close P x y at eq
  have prop : ∀ i, Street F.M C (x,i) → P.e (x,i) ∨ i=y := by
    intro i h
    have hit := h.1
    rw [eq] at hit
    rcases (show P.e (x,i) ∨ (x=x ∧ i=y) ∨ (x=y ∧ i=x) from hit) with h|h|h
    · exact .inl h
    · exact .inr h.2
    exact .inr (h.2.trans h.1)
  rcases prop _ l.street with h|h
  · rcases prop _ r.street with t|t
    · exact (ne (path_unique p h t)).elim
    exact t ▸ r.street.2
  exact h ▸ l.street.2

noncomputable def land (d : F.Duel C A) (U : Region n) :=
  fun i => d.middle U i ∨ (F.net C).fringe (union U (d.middle U)) i

theorem land_out (m : d.land U i) : ¬ F.Z i := by
  rcases m with k|⟨_,_,t⟩
  · exact d.top.off _ (d.cyclic (Arena.active_base k))
  exact t.1.2
theorem land_free (mf : f ∈ F.M) : ¬ d.land U f.1 ∧ ¬ d.land U f.2 := by
  by_cases e : C.e f
  · have inc := d.top.cy.inc e
    have aux : ∀ i j, C.v i → C.e (i,j) → Same f i j → ¬ d.land U i := by
      rintro i j m t o (u|⟨v,_,h⟩)
      · rcases u with l|⟨_,_,p,_⟩
        · exact d.free_mid l t f mf o
        exact d.no_pair p
      exact h.1.1 m
    exact ⟨aux _ _ inc.1 e (.inl ⟨rfl,rfl⟩),
      aux _ _ inc.2 (reverse_cycle d.top.cy (show C.e (f.1,f.2) from e)) (.inr ⟨rfl,rfl⟩)⟩
  have k := d.top.miss.mpr ⟨mf,e⟩
  exact ⟨fun m => d.land_out m ⟨_,k,.inl rfl⟩,fun m => d.land_out m ⟨_,k,.inr rfl⟩⟩

theorem rim_off (m : d.rim U i) : ¬ d.land U i := by
  rintro (k|⟨_,_,t⟩)
  · exact m.2 k
  exact t.1.1 (d.cyclic (d.mark_base m.1))
theorem across (s : d.arena.sep (d.marks U) (d.marks W)) (m : d.rim U i) : ¬ d.land W i := by
  rintro (k|⟨_,_,t⟩)
  · exact (Arena.clear (Arena.sep_sym s) k).1 m.1
  exact t.1.1 (d.cyclic (d.mark_base m.1))
theorem divided (s : d.arena.sep (d.marks U) (d.marks W))
    (m : d.middle U i) (k : d.middle W i) : False := by
  rcases k with ⟨_,_,_,l,_⟩|k
  · obtain ⟨_,_,_,t,_,u,_⟩ := Band.ends d.top.cy l
    exact (Arena.clear s m).2 _ (.inl u) t
  exact (Arena.clear s m).1 k.1
theorem closedA (m : d.middle A x) (c : C.v y) (e : (F.net C).Jump y x) : d.marks A y :=
  d.close_jump (fun _ k => k) d.separation m (.inl c) e
theorem closedB (m : d.middle (F.rest A) x) (c : C.v y) (e : (F.net C).Jump y x) :
    d.marks (F.rest A) y :=
  d.close_jump (fun _ k => k.symm) (Arena.sep_sym d.separation) m (.inl c) e
theorem disjoint : Apart (d.land A) (d.land (F.rest A)) := by
  rintro i (m|⟨x,u,l⟩) (k|⟨y,v,r⟩)
  · exact d.divided d.separation m k
  · exact r.1.1 (d.cyclic (Arena.active_base m))
  · exact l.1.1 (d.cyclic (Arena.active_base k))
  rcases u with u|u <;> rcases v with v|v
  · exact d.no_mixed u v l r
  · exact (Arena.clear (Arena.sep_sym d.separation) v).1
      ⟨0,Arena.active_base v,_,u,.inr ⟨_,r,l⟩⟩
  · exact (Arena.clear d.separation u).1 ⟨0,Arena.active_base u,_,v,.inr ⟨_,l,r⟩⟩
  exact (Arena.clear (Arena.sep_sym d.separation) v).1
    (d.closedA u (d.cyclic (Arena.active_base v)) (.inr ⟨_,r,l⟩))
end Duel
end LW.Multi.Context
