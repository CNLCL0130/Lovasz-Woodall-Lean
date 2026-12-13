import LovaszWoodall.Singleton
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

def mates (F : Context n) (C : Trace n) (A : Region n) :=
  fun i => ∃ j, A j ∧ (F.net C).D j i
theorem mate_sub (m : F.mates C A i) : F.Z i := by
  obtain ⟨_,_,d⟩ := m
  exact Net.dz (Net.dsym d)
theorem mate_le (sub : ∀ i, A i → F.Z i) : card A ≤ card (F.mates C A) := by
  let f := fun i => if m : F.mates C A i then choose m else i
  have l : card A ≤ ((enum (F.mates C A)).map f).length := by
    apply length_le (nd _)
    intro i m
    obtain ⟨y,p⟩ := (Net.node (H:=F.net C)).mpr (sub _ (mem.mp m))
    have z : F.mates C A y := ⟨_,mem.mp m,p⟩
    refine List.mem_map.mpr ⟨y,mem.mpr z,?_⟩
    simp only [f,dif_pos z]
    exact Net.du (Net.dsym (choose_spec z).2) (Net.dsym p)
  rw [List.length_map] at l; exact l
theorem mate_card (sub : ∀ i, A i → F.Z i) : card (F.mates C A) = card A := by
  apply Nat.le_antisymm _ (mate_le sub)
  apply Nat.le_trans (mate_le (C:=C) (A:=F.mates C A) (fun _ => mate_sub))
  apply card_mono
  rintro i ⟨j,⟨x,m,d⟩,e⟩
  exact Net.du (Net.dsym d) e ▸ m

theorem complement (sub : ∀ i, A i → F.Z i) : card A + card (F.rest A) = 2*F.N.length := by
  have eq : union A (F.rest A) = (F.net ⟨fun _ => False,fun _ => False,0⟩).Z := by
    funext i
    apply propext
    exact ⟨fun k => k.elim (sub _) And.left,fun m => or_iff_not_imp_left.mpr (fun k => ⟨m,k⟩)⟩
  have k : card (union A (F.rest A)) = _ := card_union (A:=A) (B:=F.rest A) (fun _ u m => m.2 u)
  rw [eq,Net.zcard] at k
  exact k.symm

theorem independent (m : F.mates C (F.part C a) i) (l : F.mates C (F.part C a) j)
    (ne : i ≠ j) : ¬ (F.net C).Jump i j := by
  obtain ⟨_,p,d⟩ := m
  obtain ⟨_,q,e⟩ := l
  exact Net.twin_mates d e p q ne

theorem mate_off : Apart (F.part C a) (F.mates C (F.part C a)) := by
  rintro x m ⟨_,l,d⟩
  exact private_side l m (edge d)

namespace Fixed
variable (t : F.Fixed C)
include t
theorem mate_bound (z : F.Z a) (maxi : ∀ b, F.Z b → card (F.part C b) ≤ card (F.part C a))
    (m : F.mates C (F.part C a) y) (lt : card (F.part C y) < F.N.length) :
    card (F.part C y) = card (F.part C a) ∧
    ∀ i, F.rest (F.mates C (F.part C a)) i → (F.net C).Jump y i := by
  let Y := F.mates C (F.part C a)
  let P := F.ports C (F.part C y)
  let R := fun i => F.rest Y i ∧ (F.net C).Jump y i
  have my := mate_sub m
  have cy : card Y = card (F.part C a) := mate_card (fun _ => part_sub)
  have size : card Y + card (F.rest Y) = 2*F.N.length := complement (fun _ => mate_sub)
  have large := t.large z maxi
  have ex : ∃ b, Y b ∧ b ≠ y := by
    apply byContradiction
    intro no
    have := tiny (A:=Y) (x:=y) (fun b k => byContradiction (fun e => no ⟨b,k,e⟩))
    omega
  obtain ⟨b,u,e⟩ := ex
  have out : ∀ b, Y b → b ∉ enum R ++ enum P := by
    intro i k
    simp only [List.mem_append,mem,not_or]
    exact ⟨fun v => v.1.2 k,fun v => t.off _ v.1 (mate_sub k)⟩
  have deg : F.M.length ≤ (enum R ++ enum P).length := by
    apply Net.cut (H:=F.net C) (A:=fun i => i=y) F.h.conn _ (a:=y) rfl (out _ m) (out _ u) e
      (by rintro _ rfl; exact Net.edge_out (H:=F.net C) my) (Net.edge_out (H:=F.net C) (mate_sub u))
    rintro _ j rfl k g o
    apply byContradiction
    intro ne
    apply o
    simp only [List.mem_append,mem]
    by_cases h : F.Z j
    · exact .inl ⟨⟨h,fun l => independent m l (Ne.symm ne) g⟩,g⟩
    exact .inr ⟨byContradiction (fun r => k ⟨r,h⟩),_,refl my,Net.sym g⟩
  rw [List.length_append] at deg
  change F.M.length ≤ card R + card P at deg
  have sub : ∀ i, R i → F.rest Y i := fun _ k => k.1
  have := card_mono sub
  have := t.count
  have := t.heavy z maxi
  have := maxi _ my
  have cp : card P + F.N.length = F.q + card (F.part C y) := by
    apply (t.split my).contact_count lt
    exact positive (A:=P) (by omega)
  refine ⟨by omega,?_⟩
  intro i v
  apply byContradiction
  intro no
  have := card_strict sub v (fun k => no k.2)
  omega
end Fixed
end LW.Multi.Context
