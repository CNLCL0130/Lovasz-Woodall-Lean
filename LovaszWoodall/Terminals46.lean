import LovaszWoodall.Rigid46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v i j : V n}
  {d : Strip S g x y}

theorem only_street (mg : g ∈ S.M) (e : S.C.e g) (m : EndOf g i)
    (l : Street S.M S.C (i,x)) (r : Street S.M S.C (i,y)) : x=y := by
  rcases m with eq|eq
  · subst i
    exact only_other S.o.1 e l.1 r.1 (fun z => l.2 _ mg (.inl ⟨rfl,z.symm⟩))
      (fun z => r.2 _ mg (.inl ⟨rfl,z.symm⟩))
  subst i
  exact only_other S.o.1 (reverse_cycle S.o.1 e) l.1 r.1
    (fun z => l.2 _ mg (.inr ⟨z.symm,rfl⟩)) (fun z => r.2 _ mg (.inr ⟨z.symm,rfl⟩))

theorem Rigid.terminal (h : Rigid S) (m : i ∈ usedEnds S.f S.M) : S.Mark i := by
  obtain ⟨g,mg,n,mi⟩ := used_mem.mp m
  have e : S.C.e g := Classical.byContradiction (fun k => n (S.o.2.2.2 _ mg k))
  have v := S.o.1.inc e
  have ci : S.C.v i := mi.elim (fun k => k.symm ▸ v.1) (fun k => k.symm ▸ v.2)
  have step : ∀ a x, S.D a → S.rim a x → OnSegment S.G S.M S.C i x →
      x ≠ i → Street S.M S.C (i,x) := by
    intro a x da t s ne
    rcases mi with eq|eq
    · subst i
      obtain ⟨y,b,ny,sy,db,k⟩ := port v.2 (no_common h.min _)
      exact (h.force mg e s sy ne ny da db (adjacent_mark da t.1) k).1
    subst i
    obtain ⟨y,b,ny,sy,db,k⟩ := port v.1 (no_common h.min _)
    exact (h.force mg e sy s ny ne db da k (adjacent_mark da t.1)).2
  obtain ⟨a,x,y,da,ne,l,r,s,t⟩ := h.double_at ci
  by_cases p : x=i
  · exact ⟨_,da,p ▸ l⟩
  by_cases q : y=i
  · exact ⟨_,da,q ▸ r⟩
  exact (ne (only_street (S:=S) mg e mi (step _ _ da l s p) (step _ _ da r t q))).elim

theorem ends_at (L : List (Cell S)) (nd : (ends L).Nodup) (r : Cell S) (m : r ∈ L) :
    r.a ∈ ends L ∧ r.b ∈ ends L ∧ r.a ≠ r.b := by
  induction L with
  | nil => simp at m
  | cons t L ih =>
    change (t.a::t.b::ends L).Nodup at nd
    change r.a ∈ t.a::t.b::ends L ∧ r.b ∈ t.a::t.b::ends L ∧ _
    obtain ⟨n,k⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|z
    · exact ⟨by simp,by simp,fun e => n (List.mem_cons.mpr (.inl e))⟩
    obtain ⟨a,b,h⟩ := ih (List.nodup_cons.mp k).2 z
    exact ⟨by simp [a],by simp [b],h⟩

theorem Rigid.all_marked (h : Rigid S) (ci : S.C.v i) : S.Mark i := by
  obtain ⟨L,_,all,p⟩ := rows S
  obtain ⟨r,m,v⟩ := all _ ci
  obtain ⟨l,k,ne⟩ := ends_at (S:=S) L (p.nodup_iff.mp (used_nd S.h.mat _)) r m
  have left := h.terminal (p.mem_iff.mpr l)
  have right := h.terminal (p.mem_iff.mpr k)
  by_cases x : i=r.a
  · exact x.symm ▸ left
  by_cases y : i=r.b
  · exact y.symm ▸ right
  obtain ⟨a,da,u⟩ := left
  obtain ⟨b,db,w⟩ := right
  have e : a=b := Classical.byContradiction fun n =>
    ne (separate da db n _ _ u.1 w.1 (r.seg S.o.1 r.p.ends.1 r.p.ends.2))
  subst b
  obtain ⟨j,z,n,f,g⟩ := internal r.p v x y
  obtain ⟨_,_,t⟩ := select_tight S
  have s : S.inside a i :=
    ⟨_,_,n,⟨_,_,_,u.1,w.1,r.p,r.street,f⟩,⟨_,_,_,u.1,w.1,r.p,r.street,g⟩⟩
  exact (t.empty h.many da (x:=i) (.inr (.inl s))).elim

theorem Swap.access (r : Swap d a b) (h : Rigid S) (m : r.scene.Middle x y i) :
    ∀ j, j=x ∨ j=y → Access46 S.G S.D S.f i j := by
  have old := r.middle m
  obtain ⟨c,dc,p⟩ := h.all_marked old.1
  rintro j (rfl|rfl)
  · apply access_of dc (r.sub _ r.q.ends.1) _ p (S.G.sym r.xa)
    intro e; subst c
    exact old.2.1 (h.same dc p (h.rim dc (d.sub _ d.p.ends.1) (S.G.sym r.xa)))
  apply access_of dc (r.sub _ r.q.ends.2) _ p r.by'
  intro e; subst c
  exact old.2.2 (h.same dc p (h.rim dc (d.sub _ d.p.ends.2) r.by'))
end LW.Block.Scene
