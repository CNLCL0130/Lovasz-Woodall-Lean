import LovaszWoodall.Division
namespace LW.HopOne.Arena
variable {n : Nat} {H : Arena n} {a b : V n} {A : Region n}
theorem closed (ca : H.base a) (j : H.Jump a b) (m : H.active (H.finalSet A) b) :
    H.finalSet A a := by
  rcases m with m|⟨⟨k,l⟩,y,p,⟨w,r⟩⟩
  · have band : ∀ e, Band H.G H.M H.C (H.finalSet A) e → ∃ k, Band H.G H.M H.C (H.atLevel A k) e := by
      rintro e ⟨i,t,P,⟨k,l⟩,⟨w,r⟩,p,s,h⟩
      exact ⟨k+w,_,_,_,atLevel_mono (Nat.le_add_right k w) l,atLevel_mono (Nat.le_add_left w k) r,p,s,h⟩
    obtain ⟨i,t,ne,l,r⟩ := m
    obtain ⟨u,x⟩ := band _ l
    obtain ⟨w,y⟩ := band _ r
    have z : H.mid (H.atLevel A (u+w)) b :=
      ⟨_,_,ne,x.mono (fun _ => atLevel_mono (Nat.le_add_right u w)),
        y.mono (fun _ => atLevel_mono (Nat.le_add_left w u))⟩
    exact ⟨u+w+1,.inr ⟨ca,b,.inl z,j⟩⟩
  exact ⟨k+w+1,.inr ⟨ca,b,.inr ⟨atLevel_mono (Nat.le_add_right k w) l,y,p,
    atLevel_mono (Nat.le_add_left w k) r⟩,j⟩⟩
end LW.HopOne.Arena
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
namespace Division
variable (h : F.Division C A B)
include h

noncomputable def middle (h : F.Division C A B) (U : Region n) := h.arena.active (h.marks U)
noncomputable def rim (h : F.Division C A B) (U : Region n) := fun i => h.marks U i ∧ ¬ h.middle U i

theorem mark_base (m : h.marks U x) : h.arena.base x := by
  obtain ⟨k,m⟩ := m
  induction k with
  | zero => exact m.1
  | succ k ih => exact m.elim ih And.left

theorem lift_touch (t : (F.net C).Touch z a) (o : ¬ (F.net C).fringe (union A B) z) :
    h.arena.Touch z a := by
  obtain ⟨m,i,Q,p,e⟩ := t
  have lift : ∀ {u v R}, Path (F.net C).dead.adj u v R → h.arena.Out u →
      Path h.arena.dead.adj u v R ∧ h.arena.Out v := by
    intro u v R q
    induction q with
    | one => exact fun k => ⟨.one _,k⟩
    | @join _ b c _ _ _ l r edge dis ih jh =>
      intro k
      obtain ⟨l',mb⟩ := ih k
      have mc : h.arena.Out c := by
        refine ⟨edge.2.2.1,?_⟩
        rintro (z'|⟨w,t',u⟩)
        · exact edge.2.2.2 z'
        exact mb.2 (.inr ⟨_,t',Net.touch_extend u edge.2.1 edge.1⟩)
      obtain ⟨r',md⟩ := jh mc
      exact ⟨l'.join r' ⟨edge.1,mb,mc⟩ dis,md⟩
  have oz : h.arena.Out z := ⟨m.1,fun k => k.elim m.2 o⟩
  exact ⟨oz,i,Q,(lift p oz).1,e⟩

theorem close_jump (cover : ∀ a, union A B a → U a ∨ W a)
    (s : h.arena.sep (h.marks U) (h.marks W)) (m : h.middle U x)
    (v : h.arena.base y) (j : (F.net C).Jump y x) : h.marks U y := by
  rcases j with e|⟨z,t,u⟩
  · exact Arena.closed v (.inl e) m
  by_cases l : (F.net C).fringe (union A B) z
  · obtain ⟨a,k,w⟩ := l
    rcases cover a k with b|b
    · exact ⟨0,v,a,b,.inr ⟨_,t,w⟩⟩
    exact ((Arena.clear s m).1 ⟨0,Arena.active_base m,a,b,.inr ⟨_,u,w⟩⟩).elim
  exact Arena.closed v (.inr ⟨_,h.lift_touch t l,h.lift_touch u l⟩) m

theorem inside_iff : F.inside C i ↔ ¬ (F.net C).Out i := by
  change C.v i ∨ F.Z i ↔ ¬ (¬ C.v i ∧ ¬ F.Z i)
  exact ⟨fun k u => k.elim u.1 u.2,fun k => by by_cases c : C.v i; exact .inl c; exact .inr (byContradiction (fun z => k ⟨c,z⟩))⟩
end Division
end LW.Multi.Context
