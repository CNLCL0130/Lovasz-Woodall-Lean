import LovaszWoodall.Direction
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {f g : Edge n}
  {u v : Choice G M}

def changes : Bool → List Bool → Nat
| _, [] => 0
| a, b::L => (if a=b then 0 else 1) + changes b L

def reds : List Bool → Nat
| [] => 0
| b::L => (if b then 1 else 0) + reds L

theorem no_red (L : List Bool) (h : changes false L = 0) :
    reds L = 0 ∧ ∀ i : Nat, L[i]? ≠ some true := by
  induction L with
  | nil => simp [reds]
  | cons b L ih =>
    cases b
    · simp only [changes,if_true,Nat.zero_add] at h
      obtain ⟨r,t⟩ := ih h
      exact ⟨by simp [reds,r],by intro i; cases i with
        | zero => simp
        | succ j => simpa using t j⟩
    · simp [changes] at h

theorem one_change (L : List Bool) (h : changes true L ≤ 1) (i : Nat) :
    L[i]? = some true ↔ i < reds L := by
  induction L generalizing i with
  | nil => simp [reds]
  | cons b L ih =>
    cases b
    · simp [changes] at h
      obtain ⟨r,t⟩ := no_red L (by omega)
      cases i with
      | zero => simp [reds,r]
      | succ j => simp [reds,r,t j]
    · simp [changes] at h
      cases i with
      | zero => simp [reds]; omega
      | succ j => simp [reds,ih h j,Nat.add_comm]

/-- Read from the chosen end of the switched boundary, counting
    that boundary separately. True means the starting color. -/
def RunAt (d q i : Nat) (A : Prop) :=
  ∃ L : List Bool, L.length = q ∧ 2*reds L = q ∧ 1 + changes true L = d ∧
    (A ↔ L[i]? = some true)

theorem run_coord {d q i : Nat} {A : Prop} (small : d ≤ 2)
    (r : RunAt d q i A) : A ↔ 2*i < q := by
  obtain ⟨L,_,e,k,t⟩ := r
  rw [t,one_change L (by omega)]
  omega

def Aligned (u v : Choice G M) (A B : Prop) :=
  ∃ i, RunAt u.mixed (score u.cyc M) i A ∧ RunAt v.mixed (score v.cyc M) i B

theorem color_two {A B : Prop} {X F T : V n} (best : Optimal u)
    (minV : Shortest v) (d : u.mixed = 2) (w : Aligned u v A B) :
    ColorData u X F T A B := by
  obtain ⟨i,r,t⟩ := w
  have small := best.2 v minV
  have eq : score v.cyc M = score u.cyc M :=
    Nat.add_right_cancel (v.single.trans u.single.symm)
  rw [eq] at t
  exact Or.inl ⟨d,i,run_coord (by omega) r,run_coord (by omega) t⟩

def Arrangement (r : Cut u f) (g : Edge n) :=
  Parallel r g ∨
  (u.mixed = 2 ∧ ∀ v : Choice G M, v.cyc = r.newCycle → v.edge = f → Shortest v →
    v.pr.col.red g.1 ∧ v.pr.col.blue g.2)

theorem derive_order (h : Hyp G M) (k : 3 ≤ M.length) (opt : Optimal u)
    {r : Cut u f} {t : Cut u g} (hr : ExactCut r) (ht : ExactCut t)
    (mg : MixedAt u g) (ne : g ≠ f) (order : Arrangement r g) : PairOrder r t := by
  refine ⟨mg.2.2.1,mg.2.2.2,?_⟩
  intro v eq ve sv
  refine ⟨?_,?_,survives h k sv hr ht eq ve ne⟩
  · rcases order with p|⟨d,w⟩
    · exact (parallel_data h opt.1 hr mg p eq ve).1
    exact Or.inr (fun _ no => (no (w v eq ve sv).1).elim)
  · rcases order with p|⟨d,w⟩
    · exact (parallel_data h opt.1 hr mg p eq ve).2
    exact Or.inr (fun _ no => (no (w v eq ve sv).2).elim)

theorem lemma49 (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (opt : Optimal u) (mf : MixedAt u f) (mg : MixedAt u g)
    (ne : g ≠ f)
    (order : ∀ r : Cut u f, ExactCut r → Arrangement r g) :
    ∃ t : Cut u g, ExactCut t ∧ G.adj f.1 u.edge.1 ∧ G.adj f.2 u.edge.2 ∧
      (t.x ≠ f.1 → t.x ≠ f.2 → G.adj f.1 t.x) ∧
      (t.y ≠ f.1 → t.y ≠ f.2 → G.adj f.2 t.y) := by
  obtain ⟨r,hr,a,b,ax,by',_⟩ := lemma48 h k opt.1 mf
  obtain ⟨t,ht,ag,bg,_⟩ := lemma48 h k opt.1 mg
  have o := derive_order h k opt hr ht mg ne (order r hr)
  obtain ⟨v,eq,ve,s⟩ := switched_choice h k mx bp opt.1 r
  obtain ⟨l,c,w⟩ := o.after v eq ve s
  exact ⟨t,ht,G.sym a,G.sym b,local49 h mx s ve t o.red o.blue
    (stabilize h (Or.inl ⟨rfl,rfl⟩) ag by' l)
    (stabilize h (Or.inr ⟨rfl,rfl⟩) bg ax c) w⟩

end LW
