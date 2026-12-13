import LovaszWoodall.Mates
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool
namespace Fixed
variable (t : F.Fixed C)
include t

theorem max_eq (z : F.Z a) (maxi : ∀ b, F.Z b → card (F.part C b) ≤ card (F.part C a)) :
    card (F.part C a) = F.N.length := by
  let A := F.part C a
  let Y := F.mates C A
  have le : card A ≤ F.N.length := ((F.net C).twin_size a).1
  apply byContradiction
  intro no
  have lt : card A < F.N.length := Nat.lt_of_le_of_ne le no
  have cy : card Y = card A := mate_card (fun _ => part_sub)
  have all : ∀ i, Y i → ∀ j, F.rest Y j → (F.net C).Jump i j := by
    intro i m
    exact (t.mate_bound z maxi m (Nat.lt_of_le_of_lt (maxi _ (mate_sub m)) lt)).2
  have ex : ∃ i, F.Z i ∧ ¬ union A Y i := by
    apply byContradiction
    intro no
    have l := card_mono (A:=(F.net C).Z) (B:=union A Y)
      (fun i m => byContradiction (fun k => no ⟨_,m,k⟩))
    rw [Net.zcard] at l
    change 2*F.N.length ≤ _ at l
    have e : card (union A Y) = card A+card Y := card_union mate_off
    omega
  obtain ⟨u,mu,off⟩ := ex
  obtain ⟨v,d⟩ := (Net.node (H:=F.net C)).mpr mu
  have ov : ¬ union A Y v := by
    rintro (k|⟨_,k,g⟩)
    · exact off (.inr ⟨_,k,Net.dsym (H:=F.net C) d⟩)
    exact off (.inl (Net.du (Net.dsym g) (Net.dsym (H:=F.net C) d) ▸ k))
  obtain ⟨i,j,ne,mi,mj⟩ := Multi.two (A:=A) (t.large z maxi)
  obtain ⟨x,dx⟩ := (Net.node (H:=F.net C)).mpr (part_sub mi)
  obtain ⟨y,dy⟩ := (Net.node (H:=F.net C)).mpr (part_sub mj)
  have mx : Y x := ⟨_,mi,dx⟩
  have my : Y y := ⟨_,mj,dy⟩
  have xu := all _ mx _ ⟨mu,fun k => off (.inr k)⟩
  have yv := all _ my _ ⟨Net.dz (Net.dsym (H:=F.net C) d),fun k => ov (.inr k)⟩
  have sep : Apart (fun w => w=i ∨ w=x) (fun w => w=u ∨ w=v) := by
    rintro w (rfl|rfl) (rfl|rfl)
    · exact off (.inl mi)
    · exact ov (.inl mi)
    · exact off (.inr mx)
    exact ov (.inr mx)
  have dis : Apart (fun w => (w=i ∨ w=x) ∨ w=u ∨ w=v) (fun w => w=y ∨ w=j) := by
    rintro w ((rfl|rfl)|rfl|rfl) (rfl|rfl)
    · exact mate_off _ mi my
    · exact ne rfl
    · exact ne (Net.du (Net.dsym (H:=F.net C) dx) (Net.dsym (H:=F.net C) dy))
    · exact mate_off _ mj mx
    · exact off (.inr my)
    · exact off (.inl mj)
    · exact ov (.inr my)
    exact ov (.inl mj)
  exact private_side mi mj ⟨_,((Alt.one dx).join (.one d) xu sep).join
    (.one (Net.dsym (H:=F.net C) dy)) (Net.sym yv) dis⟩

theorem bipartite (z : F.Z a) (maxi : ∀ b, F.Z b → card (F.part C b) ≤ card (F.part C a)) :
    ∃ b, F.Z b ∧ F.rest (F.part C a) = F.part C b ∧ card (F.part C a)=F.N.length := by
  have p := t.max_eq z maxi
  obtain ⟨b,d⟩ := (Net.node (H:=F.net C)).mpr z
  have mb := Net.dz (Net.dsym (H:=F.net C) d)
  have cb : card (F.part C b) = F.N.length := by
    by_cases lt : card (F.part C b) < F.N.length
    · exact (t.mate_bound z maxi ⟨a,refl z,d⟩ lt).1.trans p
    have := maxi _ mb; omega
  have sub : ∀ i, F.part C b i → F.rest (F.part C a) i :=
    fun i k => ⟨part_sub k,fun m => exclusive (trans m (inverse mb k)) (edge d)⟩
  have e := (t.split z).split_count
  refine ⟨_,mb,?_,p⟩
  funext i; apply propext
  exact ⟨fun k => byContradiction (fun no => by have := card_strict sub k no; omega),sub i⟩
end Fixed
end LW.Multi.Context
