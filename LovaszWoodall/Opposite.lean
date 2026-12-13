import LovaszWoodall.Pick
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

theorem pairs_bound (w : V n → Nat) (L : Matching n)
    (le : ∀ i ∈ L, w i.1 + w i.2 ≤ 2) :
    ((pairsEnds L).map w).sum ≤ (pairsEnds L).length ∧
      ((pairsEnds L).length ≤ ((pairsEnds L).map w).sum →
        ∀ i ∈ L, w i.1 + w i.2 = 2) := by
  induction L with
  | nil => simp [pairsEnds]
  | cons i L ih =>
    obtain ⟨l,h⟩ := ih (fun j m => le _ (List.mem_cons_of_mem _ m))
    have t := le _ (List.mem_cons_self ..)
    rw [show pairsEnds (i::L)=i.1::i.2::pairsEnds L from rfl]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨by omega,?_⟩
    intro s j m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact h (by omega) j m

def Opposite (F : Context n) (C : Trace n) (U W : Region n) :=
  ∃ g ∈ F.M, C.e g ∧ ((F.pick C U g.1 ∧ F.pick C W g.2) ∨ (F.pick C W g.1 ∧ F.pick C U g.2))
namespace Picture
variable (p : F.Picture C U W)
include p

theorem invariant (no : ¬ F.Opposite C U W) (m : f ∈ F.M) (e : C.e f) :
    F.twin C U f.1 ↔ F.twin C U f.2 := by
  have bound : ∀ i ∈ seen F.M C, F.wt C U W i.1 + F.wt C U W i.2 ≤ 2 := by
    intro i k
    obtain ⟨l,r⟩ := mem_seen.mp k
    have n : ¬ (F.pick C U i.1 ∧ F.pick C W i.2) ∨ False :=
      .inl (fun t => no ⟨_,l,r,.inl t⟩)
    have n' : ¬ (F.pick C W i.1 ∧ F.pick C U i.2) := fun t => no ⟨_,l,r,.inr t⟩
    unfold wt
    split <;> split <;> split <;> split <;> first
      | omega
      | exact (n' ⟨by assumption,by assumption⟩).elim
      | exact ((n.resolve_right id) ⟨by assumption,by assumption⟩).elim
  obtain ⟨L,_,_,q⟩ := p.t.rows
  have lo := p.row_sum L (q.nodup_iff.mp (pairs_nd (filter_mat F.h.mat _)))
  rw [← sum_perm (q.map (F.wt C U W))] at lo
  have len := q.length_eq.trans (ends_len L)
  have h := (pairs_bound _ _ bound).2 (by omega) f (mem_seen.mpr ⟨m,e⟩)
  rw [p.only (p.t.cy.inc e).1,p.only (p.t.cy.inc e).2]
  constructor
  · rintro ⟨a,b⟩
    have k : ¬ F.pick C W f.2 := fun t => no ⟨_,m,e,.inl ⟨a,t⟩⟩
    exact ⟨byContradiction (fun l => by simp [wt,a,b,k,l] at h),k⟩
  rintro ⟨a,b⟩
  have k : ¬ F.pick C W f.1 := fun t => no ⟨_,m,e,.inr ⟨t,a⟩⟩
  exact ⟨byContradiction (fun l => by simp [wt,a,b,k,l] at h),k⟩

theorem force (h : F.twin C U x) : F.Opposite C U W := by
  apply byContradiction
  intro no
  have step : ∀ i j, C.e (i,j) → (F.twin C U i ↔ F.twin C U j) := by
    intro i j e
    by_cases f : Free F.M i j
    · have t := cy_adj p.t.cy e
      have v := p.t.cy.inc e
      have d : Apart (point i).v (point j).v := fun z a b =>
        F.G.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
      have s : OnSegment F.G F.M C i j :=
        ⟨v.1,v.2,_,(Path.one _).join (.one _) ⟨⟨t,f⟩,e⟩ d⟩
      exact ⟨fun k => k.move p.t s,fun k => k.move p.t (seg_sym p.t.cy s)⟩
    obtain ⟨g,mg,o⟩ : ∃ g ∈ F.M, Same g i j := byContradiction
      (fun n => f (fun g mg o => n ⟨g,mg,o⟩))
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p.invariant no mg e
    exact (p.invariant no mg (reverse_cycle p.t.cy e)).symm
  have xcy : C.v x := by obtain ⟨_,_,_,_,_,s,_⟩ := h; exact s.1
  have go : ∀ {a b P}, Path F.G.adj a b P → (∀ f, P.e f → C.e f) →
      ∀ i, P.v i → (F.twin C U a ↔ F.twin C U i) := by
    intro a b P p
    induction p with
    | one => intro e i m; rw [show i=_ from m]
    | @join a b c d U W l r _ _ ih jh =>
      intro sub i m
      have t := ih (fun _ k => sub _ (.inl k))
      rcases (show U.v i ∨ W.v i from m) with v|v
      · exact t _ v
      exact (t _ l.ends.2).trans ((step b c (sub _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))).trans
        (jh (fun _ k => sub _ (.inr (.inl k))) _ v))
  obtain ⟨a,b,P,path,_,_,eq⟩ := p.t.cy
  have all : ∀ i, C.v i → F.twin C U i := by
    have t := go path (by rw [eq]; exact fun _ m => .inl m)
    have v := xcy; rw [eq] at v
    intro i m; rw [eq] at m
    exact (t _ m).mp ((t _ v).mpr h)

  have pos := p.t.pos
  have := p.rsize
  obtain ⟨i,k⟩ := positive (A:=W) (by omega)
  exact (all i (p.right i k)).off p.t p.sep (segment_self (p.right i k)) k

theorem opposite : F.Opposite C U W := by
  obtain ⟨_,h|h⟩ := p.some
  · exact p.force h
  obtain ⟨g,m,e,k⟩ := p.swap.force h
  exact ⟨_,m,e,k.symm⟩
end Picture
end LW.Multi.Context
