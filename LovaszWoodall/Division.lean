import LovaszWoodall.Reroute
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
def union (A B : Region n) := fun i => A i ∨ B i
def inside (F : Context n) (C : Trace n) := fun i => C.v i ∨ F.Z i
def stable (F : Context n) (C : Trace n) (A B : Region n) :=
  ∀ x y, F.Reaches C A x → F.Reaches C B y → OnSegment F.G F.M C x y → x=y
structure Division (F : Context n) (C : Trace n) (A B : Region n) : Prop extends F.Linked C A B where
  one : ∃ i, A i
  two : ∃ i, B i
  paired : ∀ i j, union A B i → (F.net C).D i j → union A B j
  quiet : ∀ i j, A i → F.Z j → (F.net C).Jump i j → union A B j
  start : F.stable C A B
namespace Division
variable (h : F.Division C A B)
include h
theorem zone (m : union A B x) : F.Z x := m.elim (h.left _) (h.right _)
theorem outside (m : C.v x) : ¬ union A B x := fun t => h.top.off _ m (h.zone t)
noncomputable def extra (_h : F.Division C A B) :=
  F.N.filter (fun f => decide (¬ union A B f.1))

@[simp] theorem extra_mem : f ∈ h.extra ↔ f ∈ F.N ∧ ¬ union A B f.1 := by simp [extra]
theorem extra_off (m : f ∈ h.extra) : ¬ union A B f.1 ∧ ¬ union A B f.2 := by
  obtain ⟨e,t⟩ := h.extra_mem.mp m
  exact ⟨t,fun k => t (h.paired _ _ k ⟨_,e,.inr ⟨rfl,rfl⟩⟩)⟩

theorem extra_vertex : SupportedBy h.extra x ↔ F.Z x ∧ ¬ union A B x := by
  constructor
  · rintro ⟨f,m,d⟩
    have e := h.extra_off m
    exact ⟨⟨_,(h.extra_mem.mp m).1,d⟩,d.elim (fun k => k.symm ▸ e.1) (fun k => k.symm ▸ e.2)⟩
  rintro ⟨⟨f,m,d⟩,u⟩
  refine ⟨_,h.extra_mem.mpr ⟨m,?_⟩,d⟩
  rcases d with rfl|rfl
  · exact u
  exact fun k => u (h.paired _ _ k ⟨_,m,.inl ⟨rfl,rfl⟩⟩)

theorem budget : card A + card B + 2*F.q + 2*h.extra.length = 2*F.M.length := by
  have t : F.Z = union (union A B) (SupportedBy h.extra) := by
    funext i; apply propext
    constructor
    · intro z
      by_cases m : union A B i
      · exact .inl m
      exact .inr (h.extra_vertex.mpr ⟨z,m⟩)
    exact fun m => m.elim (h.zone) (fun k => (h.extra_vertex.mp k).1)
  have d : Apart (union A B) (SupportedBy h.extra) := fun _ m k => (h.extra_vertex.mp k).2 m
  have l := card_union d
  change card (union (union A B) (SupportedBy h.extra)) = card (union A B) + _ at l
  have e : IsMatching F.G h.extra := filter_mat F.mat _
  have l' : card (union A B)=card A+card B := card_union h.apart
  have c := card_perm (A:=SupportedBy h.extra) (pairs_nd e) (fun _ => pairs_mem)
  rw [← t,l',c,pairs_size] at l
  have z : card F.Z=2*F.N.length := (F.net C).zcard
  have := h.top.count
  omega

noncomputable def arena (h : F.Division C A B) : Arena n where
  G := F.G
  M := F.M
  C := C
  ban := fun i => F.Z i ∨ (F.net C).fringe (union A B) i
  cy := h.top.cy
  off := by
    rintro i m (z|⟨_,_,t⟩)
    · exact h.top.off _ m z
    exact t.1.1 m
  E := h.extra
  sub := fun _ m => (h.top.miss.mp (h.extra_mem.mp m).1).1
  mat := F.h.mat
  out := fun _ m => ⟨.inl ⟨_,(h.extra_mem.mp m).1,.inl rfl⟩,
    .inl ⟨_,(h.extra_mem.mp m).1,.inr rfl⟩⟩
  used := h.top.used

theorem base : h.arena.base i ↔ F.inside C i ∧ ¬ union A B i := by
  constructor
  · rintro (c|⟨j,f,m,d⟩)
    · exact ⟨.inl c,h.outside c⟩
    have k := h.extra_vertex.mp ⟨_,m,d.elim (fun e => .inl e.1.symm) (fun e => .inr e.2.symm)⟩
    exact ⟨.inr k.1,k.2⟩
  rintro ⟨c|z,n⟩
  · exact .inl c
  obtain ⟨f,m,d⟩ := h.extra_vertex.mpr ⟨z,n⟩
  rcases d with rfl|rfl
  · exact .inr ⟨_,_,m,.inl ⟨rfl,rfl⟩⟩
  exact .inr ⟨_,_,m,.inr ⟨rfl,rfl⟩⟩

noncomputable def seed (h : F.Division C A B) (U : Region n) :=
  fun i => h.arena.base i ∧ F.Reaches C U i

theorem seed_cyc : ∀ i, h.seed A i → C.v i := by
  rintro i ⟨v,a,m,j⟩
  obtain ⟨z,t⟩ := h.base.mp v
  exact z.resolve_right (fun u => t (h.quiet _ _ m u (Net.sym j)))

theorem initial : h.arena.sep (h.seed A) (h.seed B) := by
  rintro i j l r (s|p)
  · exact h.start _ _ l.2 r.2 s
  exact (h.arena.off _ (h.seed_cyc i l) (Arena.pair_ban p)).elim

theorem clean (m : h.arena.base i ∨ h.arena.Out i) :
    ¬ (F.net C).whole (union A B) i := by
  rcases m with k|k
  · obtain ⟨v,o⟩ := h.base.mp k
    rintro (z|⟨_,_,t⟩)
    · exact o z
    exact v.elim t.1.1 t.1.2
  rintro (z|z)
  · exact k.2 (.inl (h.zone z))
  exact k.2 (.inr z)

theorem full (g : Good h.extra P) (safe : ∀ i, P.v i → h.arena.base i ∨ h.arena.Out i) :
    Good F.N P := by
  intro f m
  by_cases z : union A B f.1
  · have w := h.paired _ _ z ⟨_,m,.inl ⟨rfl,rfl⟩⟩
    exact .inr ⟨fun v => h.clean (safe _ v) (.inl z),fun v => h.clean (safe _ v) (.inl w)⟩
  exact g _ (h.extra_mem.mpr ⟨m,z⟩)

theorem no_found : ¬ h.arena.Found (h.seed A) (h.seed B) := by
  rintro ⟨x,y,P,⟨cx,a,l,j⟩,⟨cy,b,r,k⟩,no,p,g,safe,keep⟩
  obtain ⟨R,t,sub⟩ := h.conn _ _ l r
  have d : Apart (fun i => (F.net C).Touch i x ∧ (F.net C).Touch i a)
      (fun i => (F.net C).Touch i y ∧ (F.net C).Touch i b) := by
    intro i m n
    exact no.elim (fun u => u ⟨cx,b,r,.inr ⟨_,m.1,n.2⟩⟩)
      (fun u => u ⟨cy,a,l,.inr ⟨_,n.1,m.2⟩⟩)
  obtain ⟨_,_,_,q,xa,by',good,inc,_,m,e⟩ :=
    Net.lift_channels t (Net.channel j) (Net.channel k) d
  apply h.top.no_join p q _ (h.full g safe) good keep xa by' m e
  intro i v w
  apply h.clean (safe _ v)
  rcases inc _ w with z|⟨_,z,u⟩
  · exact .inl (sub _ z)
  exact .inr ⟨_,sub _ z,u⟩

noncomputable def marks (h : F.Division C A B) (U : Region n) := h.arena.finalSet (h.seed U)
theorem separation : h.arena.sep (h.marks A) (h.marks B) :=
  Arena.separation h.no_found h.seed_cyc h.initial
end Division
end LW.Multi.Context
