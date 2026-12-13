import LovaszWoodall.FirstCycle
namespace LW.Multi
open Block HopOne Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {x y z a b : V n} {f : Edge n} {C P : Trace n}

theorem filter_mat (m : IsMatching G M) (p : Edge n → Bool) : IsMatching G (M.filter p) :=
  ⟨fun _ h => m.1 _ (List.mem_filter.mp h).1,List.Pairwise.filter _ m.2⟩

noncomputable def missed (M : Matching n) (C : Trace n) := M.filter (fun e => decide (¬ C.e e))
noncomputable def seen (M : Matching n) (C : Trace n) := M.filter (fun e => decide (C.e e))
@[simp] theorem mem_missed : f ∈ missed M C ↔ f ∈ M ∧ ¬ C.e f := by simp [missed]
@[simp] theorem mem_seen : f ∈ seen M C ↔ f ∈ M ∧ C.e f := by simp [seen]
theorem partition (M : Matching n) (C : Trace n) :
    (seen M C).length=score C M ∧ (missed M C).length+score C M=M.length := by
  induction M with
  | nil => simp [seen,missed,score]
  | cons e L ih =>
    by_cases h : C.e e <;> simp [seen,missed,score,h] at * <;> omega

structure Context (n : Nat) where
  G : Graph n
  M : Matching n
  N : Matching n
  h : Hyp G M
  mx : Maximal G M
  k : 3 ≤ M.length
  many : 2 ≤ N.length
  mat : IsMatching G N

namespace Context
variable (F : Context n)
abbrev q := F.M.length - F.N.length
def Z := SupportedBy F.N
def net (C : Trace n) : Net n :=
  ⟨F.G,F.N,fun i => ¬ C.v i ∧ ¬ F.Z i,F.mat,fun _ h => h.2⟩
structure Top (C : Trace n) : Prop where
  cy : Cycle F.G.adj C
  good : Good F.M C
  rest : missed F.M C=F.N
  used : ∃ e ∈ F.M, C.e e
  best : ∀ D, Cycle F.G.adj D → Good F.M D → score D F.M ≤ score C F.M
variable {F}
theorem Top.miss (t : F.Top C) : f ∈ F.N ↔ f ∈ F.M ∧ ¬ C.e f :=
  t.rest ▸ mem_missed
theorem Top.score_eq (t : F.Top C) : score C F.M=F.q := by
  have z := (partition F.M C).2
  rw [t.rest] at z; unfold q; omega
theorem Top.count (t : F.Top C) : F.N.length+F.q=F.M.length := by
  have z := (partition F.M C).2; rw [t.rest,t.score_eq] at z; exact z
theorem Top.pos (t : F.Top C) : 1 ≤ F.q := by
  obtain ⟨_,m,e⟩ := t.used
  have l := List.length_pos_of_mem (mem_seen.mpr ⟨m,e⟩)
  rw [(partition F.M C).1,t.score_eq] at l; exact l
theorem Top.off (t : F.Top C) : Apart C.v F.Z := by
  rintro i v ⟨f,m,h⟩
  obtain ⟨l,k⟩ := t.miss.mp m
  have z := (t.good f l).resolve_left k
  exact h.elim (fun e => z.1 (e ▸ v)) (fun e => z.2 (e ▸ v))
theorem Top.replace (t : F.Top C) (cy : Cycle F.G.adj P) (off : Apart P.v F.Z)
    (keep : ∀ i ∈ F.M, C.e i → P.e i) : F.Top P := by
  have eq : ∀ i ∈ F.M, C.e i ↔ P.e i := by
    intro i m
    refine ⟨keep _ m,fun e => Classical.byContradiction ?_⟩
    exact fun z => off _ (cy.inc e).1 ⟨_,t.miss.mpr ⟨m,z⟩,.inl rfl⟩
  have s := Nat.le_antisymm (score_mono (M:=F.M) (fun i m => (eq i m).mp)).1
    (score_mono (M:=F.M) (fun i m => (eq i m).mpr)).1
  obtain ⟨_,m,z⟩ := t.used
  refine ⟨cy,?_,?_,⟨_,m,keep _ m z⟩,fun _ c d => s ▸ t.best _ c d⟩
  · intro i m
    by_cases v : C.e i
    · exact .inl (keep _ m v)
    have u := t.miss.mpr ⟨m,v⟩
    exact .inr ⟨fun a => off _ a ⟨_,u,.inl rfl⟩,fun a => off _ a ⟨_,u,.inr rfl⟩⟩
  rw [← t.rest]
  apply List.filter_congr
  intro i m; simp [eq _ m]

theorem Top.gain (t : F.Top C) (cy : Cycle F.G.adj P) (good : Good F.N P)
    (keep : ∀ i ∈ F.M, C.e i → P.e i) (m : f ∈ F.N) (e : P.e f) : False := by
  have g : Good F.M P := by
    intro i h
    by_cases v : C.e i
    · exact .inl (keep _ h v)
    exact good _ (t.miss.mpr ⟨h,v⟩)
  have l := t.best _ cy g
  obtain ⟨a,b⟩ := score_mono keep
  obtain ⟨u,v⟩ := t.miss.mp m
  exact v (b (Nat.le_antisymm a l) _ u e)

theorem Top.rows (h : F.Top C) :
    ∃ L : List (Row F.G F.M C), L.length = score C F.M ∧
      (∀ i, C.v i → ∃ r ∈ L, r.P.v i) ∧ (pairsEnds (seen F.M C)).Perm (ends L) := by
  obtain ⟨g,mg,hit⟩ := h.used
  obtain ⟨T,p,eq⟩ := openEdge h.cy hit
  have sz : 3 ≤ T.size := by
    have s : 3 ≤ C.size := by obtain ⟨_,_,_,_,_,l,e⟩ := h.cy; rw [e]; exact l
    rw [eq] at s; exact s
  have nt : ¬ T.e g := by
    intro e
    rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,_,_,rfl⟩
    · contradiction
    have t := path_unique p (show (glue (point g.1) Q g.1 z).e (g.1,g.2) from e)
      (y:=z) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    subst z
    rcases peel q with ⟨_,rfl⟩|⟨_,_,t,_,no,_⟩
    · simp [glue,point] at sz
    exact no t.ends.2
  have sub : ∀ i, T.e i → C.e i := by rw [eq]; exact fun _ h => .inl h
  obtain ⟨le,strict⟩ := score_mono (M:=F.M) (fun i _ => sub i)
  have lt : score T F.M < score C F.M :=
    Nat.lt_of_le_of_ne le (fun e => nt (strict e g mg hit))
  obtain ⟨L,l,c,a,b,k⟩ := path_rows p (C:=C) (by rw [eq]; exact fun _ m => m) sub
  have inc : ∀ i ∈ pairsEnds (seen F.M C), i ∈ ends L := by
    intro i m
    obtain ⟨e,d,h⟩ := pairs_mem.mp m
    obtain ⟨me,he⟩ := mem_seen.mp d
    rw [eq] at he
    have both : e.1 ∈ ends L ∧ e.2 ∈ ends L := by
      rcases (show T.e e ∨ Same e g.1 g.2 from he) with z|⟨u,v⟩|⟨u,v⟩
      · exact k _ me z
      · rw [u,v]; exact ⟨a,b⟩
      rw [u,v]; exact ⟨b,a⟩
    exact h.elim (fun t => t.symm ▸ both.1) (fun t => t.symm ▸ both.2)
  have := pairs_size (seen F.M C)
  have := (partition F.M C).1
  have := ends_len L
  have perm := perm_of_inclusion (L:=pairsEnds (seen F.M C)) (pairs_nd (filter_mat F.h.mat (fun e => decide (C.e e)))) inc (by omega)
  have := perm.length_eq
  exact ⟨L,by omega,fun i m => c i (by rw [eq] at m; exact m),perm⟩
end Context
end LW.Multi
