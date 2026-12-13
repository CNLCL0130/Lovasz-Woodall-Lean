import LovaszWoodall.Opposite
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool
namespace Duel
variable (d : F.Duel C A)
include d

theorem no_mixed (ma : A a) (mb : F.rest A b) (l : (F.net C).Touch z a)
    (r : (F.net C).Touch z b) : False := by
  let L := a::b::enum (both d.R d.S)
  have lt : L.length < F.M.length := by
    have := d.picture.common_count
    have := d.top.count; have := F.many
    change card (both d.R d.S)+1+1 < _
    omega
  have ex : ∃ i, A i ∧ i ≠ a := by
    apply byContradiction; intro no
    have := tiny (A:=A) (x:=a) (fun i h => byContradiction (fun e => no ⟨i,h,e⟩))
    have := d.sz; have := F.many; omega
  obtain ⟨i,mi,ne⟩ := ex
  have oi : i ∉ L := by
    simp only [L,List.mem_cons,mem,not_or]
    exact ⟨ne,fun e => d.apart _ mi (e.symm ▸ mb),
      fun k => d.top.off _ (d.picture.left _ k.1) (d.left _ mi)⟩
  have oz : z ∉ L := by
    simp only [L,List.mem_cons,mem,not_or]
    exact ⟨fun e => l.1.2 (e.symm ▸ d.left _ ma),fun e => l.1.2 (e.symm ▸ mb.1),
      fun k => l.1.1 (d.picture.left _ k.1)⟩
  obtain ⟨P,p,s⟩ := F.h.conn.2 _ lt z i oz oi
  let D := fun j => (F.net C).Touch j a ∧ (F.net C).Touch j b
  have t := Scene.carry (A:=P.v) (B:=D) p (fun _ m => m) ⟨l,r⟩ (by
    intro x y _ m e h
    have off := s _ m
    simp only [L,List.mem_cons,mem,not_or] at off
    have u := Net.touch_near (H:=F.net C) h.1.1 e
    have ja : (F.net C).Jump y a := .inr ⟨_,u,h.1⟩
    have jb : (F.net C).Jump y b := .inr ⟨_,u,h.2⟩
    have ny : ¬ F.Z y := fun k => (d.allZ k).elim
      (fun v => d.ia _ _ v ma off.1 ja) (fun v => d.ib _ _ v mb off.2.1 jb)
    have nc : ¬ C.v y := by
      intro c
      have l' := d.marked (U:=A) (x:=y) ⟨c,_,ma,ja⟩
      have r' := d.marked (U:=F.rest A) (x:=y) ⟨c,_,mb,jb⟩
      exact off.2.2 ⟨⟨l',fun w => (Arena.clear d.separation w).1 r'⟩,
        r',fun w => (Arena.clear (Arena.sep_sym d.separation) w).1 l'⟩
    exact ⟨Net.touch_extend h.1 ⟨nc,ny⟩ (F.G.sym e),Net.touch_extend h.2 ⟨nc,ny⟩ (F.G.sym e)⟩)
  exact t.1.1.2 (d.left _ mi)

theorem mateA (m : A a) (p : (F.net C).D a b) : F.rest A b :=
  ⟨Net.dz (Net.dsym p),fun k => d.ia _ _ m k (fun e => (F.net C).G.ir _ (e ▸ Net.dadj p)) (.inl (Net.dadj p))⟩
theorem mateB (m : F.rest A a) (p : (F.net C).D a b) : A b :=
  (d.allZ (Net.dz (Net.dsym p))).resolve_right
    (fun k => d.ib _ _ m k (fun e => (F.net C).G.ir _ (e ▸ Net.dadj p)) (.inl (Net.dadj p)))

theorem crossing : ∃ a b, A a ∧ F.rest A b ∧ F.G.adj a b ∧ ¬ (F.net C).D a b := by
  obtain ⟨a,ma⟩ := d.one
  obtain ⟨b,c,ne,mb,mc⟩ := Multi.two (A:=F.rest A) (by rw [d.sizeB]; exact F.many)
  have ex : ∃ i, F.rest A i ∧ ¬ (F.net C).D a i := by
    by_cases p : (F.net C).D a b
    · exact ⟨_,mc,fun k => ne (Net.du p k)⟩
    exact ⟨_,mb,p⟩
  obtain ⟨i,mi,no⟩ := ex
  obtain ⟨R,p,_⟩ := d.conn _ _ ma mi
  cases p with
  | one e => exact (no e).elim
  | @join _ x y _ P Q p q j s =>
    have nx := (Pool.adj_node (H:=F.pool C) ⟨_,p⟩)
    have ny := (Pool.adj_node (H:=F.pool C) ⟨_,q.rev⟩)
    have ne : x ≠ y := fun e => s _ p.ends.2.1 (e.symm ▸ q.ends.1)
    have off : ¬ (F.net C).D x y := fun k => s _ (p.closed p.ends.2.1 k) q.ends.1
    change (F.net C).Jump x y at j
    rcases d.allZ (Net.node.mp nx) with l|l <;> rcases d.allZ (Net.node.mp ny) with r|r
    · exact (d.ia _ _ l r ne j).elim
    · exact ⟨_,_,l,r,j.resolve_right (fun ⟨_,u,v⟩ => d.no_mixed l r u v),off⟩
    · exact ⟨_,_,r,l,F.G.sym (j.resolve_right (fun ⟨_,u,v⟩ => d.no_mixed r l v u)),
        fun k => off (Net.dsym k)⟩
    exact (d.ib _ _ l r ne j).elim
end Duel
end LW.Multi.Context
