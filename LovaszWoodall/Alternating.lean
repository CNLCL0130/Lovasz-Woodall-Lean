import LovaszWoodall.ExtraSecond
namespace LW.Multi
open Block Classical
variable {n : Nat} {a b c d u v x y z i : V n} {P Q L R : Region n}

structure Pool (n : Nat) where
  D : Rel n
  J : Rel n
  sym : ∀ {a b}, D a b → D b a
  irr : ∀ a, ¬ D a a
  uniq : ∀ {a b c}, D a b → D a c → b=c
  flip : ∀ {a b}, J a b → J b a
  link : ∀ {a b}, D a b → J a b

namespace Pool
variable (H : Pool n)
def node (x : V n) := ∃ y, H.D x y
inductive Alt : V n → V n → Region n → Prop
| one {a b} : H.D a b → Alt a b (fun i => i=a ∨ i=b)
| join {a b c d P Q} : Alt a b P → Alt c d Q → H.J b c → Apart P Q →
    Alt a d (fun i => P i ∨ Q i)
def adj (x y : V n) := ∃ P, H.Alt x y P
def twins (x y : V n) := H.node y ∧ ∀ z, H.adj y z ↔ H.adj x z
def zone (x i : V n) := H.adj x i ∨ H.twins x i
def bad (x : V n) := H.node x ∧ ∃ i, H.node i ∧ ¬ H.zone x i
noncomputable def size (x : V n) := (enum (H.adj x)).length

variable {H}
theorem Alt.ends (p : H.Alt a b P) : P a ∧ P b ∧ a ≠ b := by
  induction p with
  | one e => exact ⟨.inl rfl,.inr rfl,fun h => H.irr _ (h ▸ e)⟩
  | join _ _ _ d l r =>
    exact ⟨.inl l.1,.inr r.2.1,fun e => d _ (e ▸ l.1) r.2.1⟩

theorem Alt.rev (p : H.Alt a b P) : H.Alt b a P := by
  induction p with
  | @one a b e =>
    rw [show (fun i => i=a ∨ i=b) = (fun i => i=b ∨ i=a) from funext fun _ => propext or_comm]
    exact .one (H.sym e)
  | @join a b c d P Q _ _ e s l r =>
    rw [show (fun i => P i ∨ Q i) = (fun i => Q i ∨ P i) from funext fun _ => propext or_comm]
    exact .join r l (H.flip e) s.symm

theorem Alt.mate (p : H.Alt a b P) (m : P i) : ∃ j, H.D i j ∧ P j := by
  induction p with
  | one e =>
    rcases m with rfl|rfl
    · exact ⟨_,e,.inr rfl⟩
    exact ⟨_,H.sym e,.inl rfl⟩
  | join _ _ _ _ l r =>
    rcases m with k|k
    · obtain ⟨_,e,t⟩ := l k; exact ⟨_,e,.inl t⟩
    obtain ⟨_,e,t⟩ := r k; exact ⟨_,e,.inr t⟩

theorem Alt.closed (p : H.Alt a b P) (m : P x) (e : H.D x y) : P y := by
  obtain ⟨_,t,k⟩ := p.mate m
  exact H.uniq t e ▸ k

theorem Alt.split (p : H.Alt a b P) (m : P x) :
    ∃ y Q, (y=a ∨ y=b) ∧ H.Alt x y Q ∧ ∀ i, Q i → P i := by
  induction p with
  | one e =>
    rcases m with rfl|rfl
    · exact ⟨_,_,.inr rfl,.one e,fun _ h => h⟩
    exact ⟨_,_,.inl rfl,(Alt.one e).rev,fun _ h => h⟩
  | @join a b c d U W p q e s l r =>
    rcases m with k|k
    · obtain ⟨_,_,h,t,z⟩ := l k
      rcases h with rfl|rfl
      · exact ⟨_,_,.inl rfl,t,fun _ m => .inl (z _ m)⟩
      exact ⟨_,_,.inr rfl,t.join q e (fun _ m => s _ (z _ m)),fun _ m => m.imp_left (z _)⟩
    obtain ⟨_,_,h,t,z⟩ := r k
    rcases h with rfl|rfl
    · exact ⟨_,_,.inl rfl,(p.join t.rev e (fun _ m v => s _ m (z _ v))).rev,
        fun _ m => m.imp_right (z _)⟩
    exact ⟨_,_,.inr rfl,t,fun _ m => .inr (z _ m)⟩

theorem Alt.meet (p : H.Alt a b P) (q : H.Alt x y Q) (h : ¬ Apart P Q) :
    ∃ z T, (z=x ∨ z=y) ∧ H.Alt a z T ∧ ∀ i, T i → P i ∨ Q i := by
  induction p with
  | @one a b e =>
    have m : Q a := by
      apply Classical.byContradiction; intro n; apply h
      rintro i (rfl|rfl) k
      · exact n k
      exact n (q.closed k (H.sym e))
    obtain ⟨_,_,z,t,l⟩ := q.split m
    exact ⟨_,_,z,t,fun _ m => .inr (l _ m)⟩
  | @join a b c d U W p r e s l k =>
    by_cases m : Apart U Q
    · obtain ⟨_,_,z,t,v⟩ := k (fun g => h (fun _ w i => w.elim (fun j => m _ j i) (fun j => g _ j i)))
      have sep := fun i u w => (v i w).elim (s i u) (m i u)
      exact ⟨_,_,z,p.join t e sep,fun _ w => w.elim (fun j => .inl (.inl j))
        (fun j => (v _ j).imp_left Or.inr)⟩
    obtain ⟨_,_,z,t,v⟩ := l m
    exact ⟨_,_,z,t,fun _ w => (v _ w).imp_left Or.inl⟩

theorem adj_sym (m : H.adj x y) : H.adj y x := by
  obtain ⟨_,p⟩ := m; exact ⟨_,p.rev⟩
theorem adj_node (m : H.adj x y) : H.node y := by
  obtain ⟨_,p⟩ := m; obtain ⟨_,e,_⟩ := p.mate p.ends.2.1; exact ⟨_,e⟩
theorem no_loop (H : Pool n) (x : V n) : ¬ H.adj x x := fun ⟨_,p⟩ => p.ends.2.2 rfl
theorem edge (e : H.D x y) : H.adj x y := ⟨_,.one e⟩
theorem exclusive (t : H.twins x y) : ¬ H.adj x y := fun h => H.no_loop y ((t.2 y).mpr h)
theorem self (m : H.node x) : H.twins x x := ⟨m,fun _ => Iff.rfl⟩
theorem private_side (p : H.twins a x) (q : H.twins a y) : ¬ H.adj x y :=
  fun e => exclusive q ((p.2 y).mp e)
theorem nesting (e : H.J x z) (m : H.adj a x) (no : ¬ H.adj a z) :
    ∀ y, H.adj z y → H.adj a y := by
  rintro y ⟨Q,q⟩
  obtain ⟨P,p⟩ := m
  by_cases d : Apart P Q
  · exact ⟨_,p.join q e d⟩
  obtain ⟨_,_,h,t,_⟩ := p.meet q d
  exact h.elim (fun k => (no ⟨_,k ▸ t⟩).elim) (fun k => ⟨_,k ▸ t⟩)

structure Least (H : Pool n) (x : V n) : Prop where
  fail : H.bad x
  low : ∀ z, H.bad z → H.size x ≤ H.size z

theorem Least.eq (h : H.Least a) (m : H.node z) (sub : ∀ y, H.adj z y → H.adj a y) :
    H.twins a z := by
  by_cases f : H.bad z
  · have p := perm_of_inclusion (nd (H.adj z)) (R:=enum (H.adj a))
      (fun i h => mem.mpr (sub _ (mem.mp h))) (h.low z f)
    exact ⟨m,fun i => by simpa using (p.mem_iff (a:=i))⟩
  have v : H.zone z a := Classical.byContradiction (fun n => f ⟨m,_,h.fail.1,n⟩)
  have e := v.resolve_left (fun k => H.no_loop a (sub _ k))
  exact ⟨m,fun i => (e.2 i).symm⟩

theorem Least.closed (h : H.Least a) (u : H.adj a x) (m : H.node y) (j : H.J x y) :
    H.zone a y := by
  by_cases t : H.adj a y
  · exact .inl t
  exact .inr (h.eq m (nesting j u t))

theorem Least.paired (h : H.Least a) (m : H.zone a x) (e : H.D x y) : H.zone a y :=
  m.elim (fun i => h.closed i ⟨_,H.sym e⟩ (H.link e))
    (fun i => .inl ((i.2 _).mp (edge e)))

theorem Least.internal (h : H.Least a) (t : H.twins a x) (p : H.Alt x y P) :
    ∀ i, P i → H.zone a i := by
  have aux : ∀ {b c R}, H.Alt b c R → H.zone a b →
      (∀ i T, H.Alt b i T → (∀ j, T j → R j) → H.adj a i) → ∀ i, R i → H.zone a i := by
    intro b c R u
    induction u with
    | one e =>
      rintro z _ i (rfl|rfl)
      · exact z
      exact h.paired z e
    | @join b i j c U W u v e d l r =>
      intro z pre k m
      rcases m with w|w
      · exact l z (fun _ _ p sub => pre _ _ p (fun _ t => .inl (sub _ t))) _ w
      have q := h.closed (pre _ _ u (fun _ t => .inl t)) (adj_node (adj_sym ⟨_,v⟩)) e
      exact r q (fun _ _ p s => pre _ _ (u.join p e (fun _ m k => d _ m (s _ k)))
        (fun _ m => m.imp_right (s _))) _ w
  exact aux p (.inr t) (fun _ _ q _ => (t.2 _).mp ⟨_,q⟩)

theorem transfer {K : Pool n} (t : H.twins a x)
    (same : ∀ i j, K.D i j → H.D i j)
    (sub : ∀ i j, H.adj a i → K.J i j → H.J i j)
    (p : K.Alt x y P) : H.Alt x y P := by
  have aux : ∀ {b c R}, K.Alt b c R →
      (∀ i T, H.Alt b i T → (∀ j, T j → R j) → H.adj a i) → H.Alt b c R := by
    intro b c R u
    induction u with
    | one e => exact fun _ => .one (same _ _ e)
    | @join b i j c U W u v e d l r =>
      intro pre
      have z := l (fun _ _ p s => pre _ _ p (fun _ t => .inl (s _ t)))
      have k := sub _ _ (pre _ _ z (fun _ t => .inl t)) e
      have q := r (fun _ _ p s => pre _ _ (z.join p k (fun _ m w => d _ m (s _ w)))
        (fun _ m => m.imp_right (s _)))
      exact z.join q k d
  exact aux p (fun _ _ q _ => (t.2 _).mp ⟨_,q⟩)

theorem Least.outside (h : H.Least a) : ∃ i j, H.D i j ∧ ¬ H.zone a i ∧ ¬ H.zone a j := by
  obtain ⟨i,⟨j,e⟩,z⟩ := h.fail.2
  exact ⟨_,_,e,z,fun m => z (h.paired m (H.sym e))⟩
end Pool
end LW.Multi
