import LovaszWoodall.NoExtra
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool
abbrev pool (F : Context n) (C : Trace n) := (F.net C).pool

theorem bad_split (t : F.Top C) (l : (F.pool C).Least a) :
    F.Linked C ((F.pool C).adj a) ((F.pool C).twins a) := by
  refine ⟨t,fun _ m => Net.node.mp (adj_node m),fun _ m => Net.node.mp m.1,
    fun _ m k => exclusive k m,?_⟩
  intro i j u v
  obtain ⟨R,p⟩ := (v.2 i).mpr u
  exact ⟨_,p.rev,l.internal v p⟩

theorem still_bad {H : Pool n} (m : H.node a) (e : H.D i j)
    (l : ¬ H.adj a i) (r : ¬ H.adj a j) : H.bad a := by
  exact ⟨m,i,⟨_,e⟩,fun k => r (((k.resolve_left l).2 j).mp (edge e))⟩

theorem no_bad_split (l : (F.pool C).Least a)
    (h : F.Division C ((F.pool C).adj a) ((F.pool C).twins a)) : False := by
  let H := F.pool C
  obtain ⟨i,j,d,u,v⟩ := l.outside
  have lt : F.N.length < F.M.length := by have := h.top.count; have := h.top.pos; omega
  have la : h.Live (H.adj a) := by
    apply byContradiction
    intro no
    exact Nat.not_le_of_gt lt (Nat.le_trans (h.dormant (fun _ => Iff.rfl) h.apart h.one no)
      ((F.net C).twin_size a).1)
  have lb : h.Live (H.twins a) := by
    apply byContradiction
    intro no
    have big : F.M.length ≤ card (H.adj a) :=
      h.dormant (U:=H.twins a) (W:=H.adj a) (fun _ => or_comm) h.apart.symm h.two no
    have closed : ∀ x y, H.zone a x → H.node y → H.J x y → H.zone a y := by
      rintro x y (m|m) k e
      · exact l.closed m k e
      exact byContradiction (fun o => no ⟨_,h.base.mpr ⟨.inr (Net.node.mp k),o⟩,_,m,H.flip e⟩)
    have prop : ∀ {x y R}, H.Alt x y R → H.zone a x → H.zone a y := by
      intro x y R p
      induction p with
      | one e => exact fun m => l.paired m e
      | join _ q e _ ih jh => exact fun m => jh (closed _ _ (ih m) (adj_node (adj_sym ⟨_,q⟩)) e)
    have off : ∀ y, H.adj i y → ¬ H.zone a y := fun _ ⟨_,p⟩ k => u (prop p.rev k)
    obtain ⟨b,g⟩ := l.fail.1
    have bi := still_bad (H:=H) (a:=i) ⟨_,d⟩ g
      (fun e => off _ e (.inr (self l.fail.1))) (fun e => off _ e (.inl (edge g)))
    have le : card (H.adj a) ≤ card (H.adj i) := l.low _ bi
    have dis : Apart (H.adj a) (H.adj i) := fun _ m k => off _ k (.inl m)
    have t := card_mono (A:=union (H.adj a) (H.adj i)) (B:=(F.net C).Z)
      (fun _ y => y.elim (fun k => Net.node.mp (adj_node k)) (fun k => Net.node.mp (adj_node k)))
    have e : card (union (H.adj a) (H.adj i)) = _ := card_union dis
    rw [e,Net.zcard] at t
    change _ ≤ 2*F.N.length at t
    omega
  have z := (h.extra_vertex (x:=i)).mpr ⟨Net.dz (H:=F.net C) d,u⟩
  obtain ⟨_,m,_⟩ := z
  exact h.no_extra la lb m

theorem least_stable (t : F.Top C) (l : (F.pool C).Least a)
    (low : ∀ P, F.Top P → (F.pool P).bad a → (F.pool C).size a ≤ (F.pool P).size a)
    (least : ∀ P, F.Top P → (F.pool P).bad a → (F.pool P).size a = (F.pool C).size a →
      card ((F.net C).fringe ((F.pool C).adj a)) ≤ card ((F.net P).fringe ((F.pool P).adj a))) :
    F.stable C ((F.pool C).adj a) ((F.pool C).twins a) := by
  intro x y u v s
  apply byContradiction
  intro ne
  obtain ⟨P,g⟩ := (bad_split t l).change s ne u v
  have sub : ∀ i, (F.pool P).adj a i → (F.pool C).adj a i := by
    rintro i ⟨_,p⟩
    exact ⟨_,Pool.transfer (K:=F.pool P) (self l.fail.1) (fun _ _ m => m) (fun _ _ k => g.jump (.inl k)) p⟩
  obtain ⟨i,j,d,r,w⟩ := l.outside
  have b := still_bad (H:=F.pool P) (a:=a) l.fail.1 d
    (fun e => r (.inl (sub _ e))) (fun e => w (.inl (sub _ e)))
  have k := low _ g.top b
  have eq : (F.pool P).adj a = (F.pool C).adj a := by
    funext z
    apply propext
    have e := perm_of_inclusion (nd ((F.pool P).adj a)) (R:=enum ((F.pool C).adj a))
      (fun _ m => mem.mpr (sub _ (mem.mp m))) k
    simpa using (e.mem_iff (a:=z))
  have le := least _ g.top b (by unfold size; rw [eq])
  rw [eq] at le
  exact Nat.not_le_of_gt (g.smaller (U:=(F.pool C).adj a) (fun _ m => m) (fun _ m => .inl m)) le

theorem multipartite (t : F.Top C) (m : (F.pool C).node a) (k : (F.pool C).node i) :
    (F.pool C).zone a i := by
  apply byContradiction
  intro no
  let D := fun x : Trace n × V n => F.Top x.1 ∧ (F.pool x.1).bad x.2
  let w := fun x : Trace n × V n => (F.pool x.1).size x.2
  let f := fun x : Trace n × V n => card ((F.net x.1).fringe ((F.pool x.1).adj x.2))
  obtain ⟨x,g,lo⟩ := min_nat D w ⟨(C,a),t,m,i,k,no⟩
  obtain ⟨⟨P,b⟩,⟨⟨p,h⟩,e⟩,low⟩ := min_nat (fun y => D y ∧ w y=w x) f ⟨x,g,rfl⟩
  have small : ∀ Q j, F.Top Q → (F.pool Q).bad j → (F.pool P).size b ≤ (F.pool Q).size j :=
    fun Q j u v => Nat.le_trans (Nat.le_of_eq e) (lo (Q,j) ⟨u,v⟩)
  have l : (F.pool P).Least b := ⟨h,fun j => small _ j p⟩
  have s := least_stable p l (fun Q => small Q b)
    (fun Q u v eq => low (Q,b) ⟨⟨u,v⟩,eq.trans e⟩)
  obtain ⟨j,d⟩ := l.fail.1
  exact no_bad_split l ⟨bad_split p l,⟨_,edge d⟩,⟨_,self l.fail.1⟩,
    fun _ _ u v => l.paired u v,fun _ _ u v => l.closed u (Net.node.mpr v),s⟩
#print axioms multipartite
end LW.Multi.Context
