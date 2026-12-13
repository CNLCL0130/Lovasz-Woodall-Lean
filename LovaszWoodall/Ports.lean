import LovaszWoodall.Fixed
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
namespace Division
variable (h : F.Division C A (F.rest A))
include h

theorem cold (lt : card A < F.N.length) (x : V n) : ¬ h.middle A x := by
  by_cases a : h.Live A
  · exact h.no_mid a lt
  have no : ∀ i, ¬ h.marks A i := by
    rintro i ⟨k,m⟩
    induction k generalizing i with
    | zero => exact a ⟨_,m⟩
    | succ k ih =>
      rcases m with u|⟨_,j,u,_⟩
      · exact ih i u
      rcases u with ⟨_,_,_,⟨_,_,_,l,_⟩,_⟩|u
      · exact ih _ l
      exact ih _ u.1
  rintro (⟨_,_,_,⟨_,_,_,l,_⟩,_⟩|u)
  · exact no _ l
  exact no _ u.1

theorem marked (m : F.ports C U x) : h.marks U x := ⟨0,.inl m.1,m.2⟩
theorem unheated (no : ∀ i, ¬ h.middle U i) : h.rim U = F.ports C U := by
  funext x; apply propext
  refine ⟨?_,fun k => ⟨h.marked k,no _⟩⟩
  rintro ⟨⟨k,m⟩,_⟩
  induction k with
  | zero => exact ⟨h.cyclic m.1,m.2⟩
  | succ k ih =>
    rcases m with u|⟨_,j,u,_⟩
    · exact ih u
    exact (no _ (Arena.active_mono u (fun _ l => ⟨_,l⟩))).elim
theorem contact_count (lt : card A < F.N.length) (a : ∃ x, F.ports C A x) :
    card (F.ports C A) + F.N.length = F.q + card A := by
  rw [← h.unheated (h.cold lt)]
  exact h.rim_count (by unfold Live; rw [h.seed_eq]; exact a) (Nat.le_of_lt lt)

theorem ports_sep (l : F.ports C A x) (r : F.ports C (F.rest A) y)
    (s : OnSegment F.G F.M C x y) : x=y :=
  h.separation _ _ (h.marked l) (h.marked r) (.inl s)

theorem no_inner (lt : card A < F.N.length) (i : V n) :
    ¬ Inner F.G F.M C (F.ports C A) i :=
  fun k => h.cold lt _ (.inl (Board.mid_mono (H:=h.arena.toBoard) k (fun _ => h.marked)))
end Division
namespace Fixed
variable (t : F.Fixed C)
include t
theorem many_ports (a : F.Z x) :
    ∃ i j, i ≠ j ∧ F.ports C F.Z i ∧ F.ports C F.Z j ∧ OnSegment F.G F.M C i j := by
  apply byContradiction
  intro no
  obtain ⟨L,len,s,p⟩ := t.rows
  have unique : ∀ r ∈ L, ∀ i j, r.P.v i → r.P.v j → F.ports C F.Z i → F.ports C F.Z j → i=j :=
    fun r _ _ _ u v m k => byContradiction (fun e => no ⟨_,_,e,m,k,r.seg t.cy u v⟩)
  let K := L.map (fun r => r.P.v)
  have le := single_cap (A:=F.ports C F.Z) K (by
    intro U m
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨i,j,e,⟨l,u⟩,w,v⟩ := Multi.two (A:=both (F.ports C F.Z) r.P.v) lt
    exact e (unique _ k _ _ u v l w))
  have lo := tally_le (A:=F.ports C F.Z) K (by
    intro i m
    obtain ⟨r,k,v⟩ := s _ m.1
    exact ⟨_,List.mem_map.mpr ⟨_,k,rfl⟩,v⟩)
  have e : K.length=F.q := by simp [K,len,t.score_eq]
  have ex : ∃ y, C.v y ∧ ¬ F.ports C F.Z y := by
    apply byContradiction
    intro n
    have pos := t.pos
    obtain ⟨r,k⟩ := List.exists_mem_of_ne_nil (l:=L) (by intro h; rw [h,List.length_nil,t.score_eq] at len; omega)
    have all : ∀ i, r.P.v i → F.ports C F.Z i :=
      fun i m => byContradiction (fun v => n ⟨_,r.inside _ m,v⟩)
    exact Division.row_ne (F:=F) L (p.nodup_iff.mp (pairs_nd (filter_mat F.h.mat _))) _ k
      (unique _ k _ _ r.p.ends.1 r.p.ends.2 (all _ r.p.ends.1) (all _ r.p.ends.2))
  obtain ⟨y,c,o⟩ := ex
  have d : F.M.length ≤ card (F.ports C F.Z) := by
    apply Net.cut (H:=F.net C) F.h.conn (enum (F.ports C F.Z)) a
      (fun k => t.off _ (mem.mp k).1 a) (fun k => o (mem.mp k)) (t.off _ c)
      (fun _ k => Net.edge_out (H:=F.net C) k) (fun u => u.1 c)
    intro i j m w g off
    exact byContradiction (fun k => off (mem.mpr ⟨byContradiction (fun r => w ⟨r,k⟩),_,m,Net.sym g⟩))
  have := t.count; have := F.many; omega

theorem max_part (z : F.Z x) : ∃ a, F.Z a ∧ ∀ b, F.Z b → card (F.part C b) ≤ card (F.part C a) :=
  attain F.Z (fun i => card (F.part C i)) n (fun _ _ => card_le _) ⟨_,z⟩

theorem heavy (z : F.Z a) (maxi : ∀ b, F.Z b → card (F.part C b) ≤ card (F.part C a)) :
    F.N.length < F.q + card (F.part C a) := by
  obtain ⟨i,_,_,⟨m,b,k,j⟩,_⟩ := t.many_ports z
  by_cases l : card (F.part C b) < F.N.length
  · have := (t.split k).contact_count l ⟨_,m,b,refl k,j⟩
    have := at_least (A:=F.ports C (F.part C b)) (x:=i) ⟨m,b,refl k,j⟩
    have := maxi _ k
    omega
  have := maxi _ k; have := t.pos; omega
end Fixed
end LW.Multi.Context
