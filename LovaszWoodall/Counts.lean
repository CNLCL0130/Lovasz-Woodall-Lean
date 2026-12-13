import LovaszWoodall.Channels
namespace LW.Multi
open Block Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {i x y a b : V n} {A B : Region n}

noncomputable def card (A : Region n) := (enum A).length
theorem card_le (A : Region n) : card A ≤ n := by
  simpa [card,enum] using (List.length_filter_le (fun i => decide (A i)) (List.finRange n))
theorem card_mono (s : ∀ i, A i → B i) : card A ≤ card B :=
  length_le (nd _) (fun _ h => mem.mpr (s _ (mem.mp h)))
theorem card_strict (s : ∀ i, A i → B i) (m : B x) (k : ¬ A x) : card A < card B := by
  apply Nat.lt_of_not_ge
  intro le
  have p := perm_of_inclusion (nd A) (R:=enum B) (fun _ h => mem.mpr (s _ (mem.mp h))) le
  exact k (mem.mp (p.mem_iff.mpr (mem.mpr m)))
theorem card_perm {L : List (V n)} (h : L.Nodup) (s : ∀ i, i ∈ L ↔ A i) : card A=L.length :=
  Nat.le_antisymm (length_le (nd A) (fun _ m => (s _).mpr (mem.mp m)))
    (length_le h (R:=enum A) (fun _ m => mem.mpr ((s _).mp m)))
theorem card_union (h : Apart A B) : card (fun i => A i ∨ B i) = card A + card B := by
  have d : (enum A ++ enum B).Nodup := List.pairwise_append.mpr
    ⟨nd _,nd _,fun _ m _ t eq => h _ (mem.mp m) (eq.symm ▸ mem.mp t)⟩
  exact (card_perm d (by simp)).trans (List.length_append)

theorem min_nat {α : Type} (Q : α → Prop) (w : α → Nat) (ex : ∃ x, Q x) :
    ∃ x, Q x ∧ ∀ y, Q y → w x ≤ w y := by
  obtain ⟨x,m⟩ := ex
  obtain ⟨z,⟨q,l⟩,f⟩ := attain (fun y => Q y ∧ w y ≤ w x) (fun y => w x - w y)
    (w x) (fun _ _ => Nat.sub_le _ _) ⟨x,m,Nat.le_refl _⟩
  refine ⟨_,q,?_⟩
  intro y h
  by_cases e : w y ≤ w x
  · have := f y ⟨h,e⟩; omega
  omega

theorem pairs_mem : i ∈ pairsEnds M ↔ SupportedBy M i := by
  simp [pairsEnds,SupportedBy,EndOf]
theorem pairs_size (M : Matching n) : (pairsEnds M).length = 2*M.length := by
  induction M with
  | nil => rfl
  | cons f L ih =>
    change (f.1::f.2::pairsEnds L).length=_
    simp only [List.length_cons]; omega

theorem pairs_nd (m : IsMatching G M) : (pairsEnds M).Nodup := by
  induction M with
  | nil => simp [pairsEnds]
  | cons e L ih =>
    obtain ⟨dis,d⟩ := List.pairwise_cons.mp m.2
    have t := ih ⟨fun _ h => m.1 _ (List.mem_cons_of_mem _ h),d⟩
    change (e.1::e.2::pairsEnds L).Nodup
    simp only [List.nodup_cons,List.mem_cons]
    have ne : e.1 ≠ e.2 := by
      have adj := m.1 e (by simp)
      intro eq; rw [eq] at adj; exact G.ir _ adj
    refine ⟨fun h => ?_,?_,t⟩
    · obtain ⟨i,mi,o⟩ := pairs_mem.mp (h.resolve_left ne)
      exact o.elim (dis i mi).1 (dis i mi).2.1
    intro h
    obtain ⟨i,mi,o⟩ := pairs_mem.mp h
    exact o.elim (dis i mi).2.2.1 (dis i mi).2.2.2

namespace Net
variable {H : Net n}
theorem zcard (H : Net n) : card H.Z=2*H.N.length :=
  (card_perm (pairs_nd H.mat) (fun _ => pairs_mem)).trans (pairs_size _)

theorem degree {k : Nat} (conn : KConnected H.G k) (many : k < card H.Z)
    (h : ¬ H.Out a) (L : List (V n)) (no : a ∉ L)
    (inc : ∀ i, ¬ H.Out i → H.Jump a i → i ≠ a → i ∈ L) : k ≤ L.length := by
  apply Nat.le_of_not_gt
  intro lt
  have ex : ∃ b, H.Z b ∧ b ∉ a::L := by
    apply Classical.byContradiction
    intro v
    have t : card H.Z ≤ (a::L).length := length_le (nd _) (fun i m =>
      Classical.byContradiction (fun n => v ⟨i,mem.mp m,n⟩))
    simp only [List.length_cons] at t
    omega
  obtain ⟨b,z,v⟩ := ex
  simp only [List.mem_cons,not_or] at v
  exact Nat.not_le_of_gt lt (cut (H:=H) (A:=fun i => i=a) conn L rfl no v.2 v.1
    (fun _ e => e.symm ▸ h) (edge_out z) (by
      rintro i j rfl o m t
      exact Classical.byContradiction (fun n => t (inc _ o m n))))

theorem independent_size (sub : ∀ i, A i → H.Z i) (ind : ∀ i j, A i → A j → ¬ H.D i j) :
    card A ≤ H.N.length ∧ (card A=H.N.length → ∀ i j, H.D i j → A i ∨ A j) := by
  let pick := fun e : Edge n => if A e.1 then e.1 else e.2
  have c : ∀ i ∈ enum A, i ∈ H.N.map pick := by
    intro i m
    have t := mem.mp m
    obtain ⟨e,me,d⟩ := sub _ t
    refine List.mem_map.mpr ⟨e,me,?_⟩
    rcases d with rfl|rfl
    · simp [pick,t]
    have no : ¬ A e.1 := fun q => ind _ _ q t ⟨_,me,.inl ⟨rfl,rfl⟩⟩
    simp [pick,no]
  have le := length_le (nd _) c
  rw [List.length_map] at le
  refine ⟨le,?_⟩
  intro eq i j d
  have p := perm_of_inclusion (nd _) c (by rw [List.length_map]; exact Nat.le_of_eq eq.symm)
  obtain ⟨e,m,h⟩ := d
  have t := mem.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨_,m,rfl⟩))
  have w : A e.1 ∨ A e.2 := by
    by_cases k : A e.1
    · exact .inl k
    exact .inr (by simpa [pick,k] using t)
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at w
  · exact w
  exact w.symm
end Net
end LW.Multi
