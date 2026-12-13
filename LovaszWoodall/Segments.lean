import LovaszWoodall.Hopping
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {f : Edge n} {a b c d x y z w : V n}

/- A path gluing lemma for the opposite-mark obstruction of 4.6 and
   the forbidden order of 4.9. Internal paths can be reversed beforehand. -/
structure Ring (G : Graph n) (M : Matching n) where
  a : V n
  b : V n
  c : V n
  d : V n
  x : V n
  y : V n
  z : V n
  w : V n
  P : Trace n
  Q : Trace n
  U : Trace n
  W : Trace n
  p : Path G.adj a b P
  q : Path G.adj c d Q
  u : Path G.adj x y U
  t : Path G.adj z w W
  pq : Apart P.v Q.v
  pu : Apart P.v U.v
  pw : Apart P.v W.v
  qu : Apart Q.v U.v
  qw : Apart Q.v W.v
  uw : Apart U.v W.v
  bc : G.adj b c
  dx : G.adj d x
  yz : G.adj y z
  wa : G.adj w a
  cover : ∀ e ∈ M, P.e e ∨ Q.e e ∨ U.e e ∨ W.e e ∨
    Same e b c ∨ Same e d x ∨ Same e y z ∨ Same e w a

theorem ring_cycle (r : Ring G M) : Goal G M := by
  have sep : Apart (glue r.P r.Q r.b r.c).v (glue r.U r.W r.y r.z).v := by
    intro v h k
    rcases (show r.P.v v ∨ r.Q.v v from h) with i|i <;>
      rcases (show r.U.v v ∨ r.W.v v from k) with j|j
    · exact r.pu _ i j
    · exact r.pw _ i j
    · exact r.qu _ i j
    · exact r.qw _ i j
  have p := (r.p.join r.q r.bc r.pq).join (r.u.join r.t r.yz r.uw) r.dx sep
  refine ⟨_,⟨_,_,_,p,r.wa,?_,rfl⟩,?_⟩
  · have := r.p.size_pos
    have := r.q.size_pos
    have := r.u.size_pos
    simp only [glue]; omega
  · intro e he
    rcases r.cover e he with l|l|l|l|l|l|l|l
    · exact Or.inl (Or.inl (Or.inl l))
    · exact Or.inl (Or.inl (Or.inr (Or.inl l)))
    · exact Or.inl (Or.inr (Or.inl (Or.inl l)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl l))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr l)))
    · exact Or.inl (Or.inr (Or.inr l))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr l))))
    · exact Or.inr (flip.mp l)

/- Retained marks are lists, with no repetition on a given side. -/
structure Marks (n : Nat) where
  left : List (V n)
  right : List (V n)
  ln : left.Nodup
  rn : right.Nodup
  ll : left.length ≤ 2
  rl : right.length ≤ 2

theorem single_mark (l : List (V n)) (nd : l.Nodup) (all : ∀ x ∈ l, x = a) :
    l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have e := (all x (by simp)).trans (all y (by simp)).symm
      subst y
      simp at nd

def Conflict (G : Graph n) (M : Matching n) (r : Marks n) :=
  ∀ x ∈ r.left, ∀ y ∈ r.right, x ≠ y → Nonempty (Ring G M)

theorem mark_bound (no : ¬ Goal G M) (r : Marks n) (h : Conflict G M r) :
    r.left.length + r.right.length ≤ 2 := by
  have eq : ∀ x ∈ r.left, ∀ y ∈ r.right, x = y := by
    intro x hx y hy
    apply Classical.byContradiction
    intro ne
    obtain ⟨t⟩ := h x hx y hy ne
    exact no (ring_cycle t)
  have l := r.ll
  have k := r.rl
  cases u : r.left with
  | nil => simpa using k
  | cons x xs =>
    cases v : r.right with
    | nil => simpa [u] using l
    | cons y ys =>
      have hx : x ∈ r.left := by simp [u]
      have hy : y ∈ r.right := by simp [v]
      have t := single_mark _ r.ln (fun z hz => eq z hz y hy)
      have s := single_mark _ r.rn (fun z hz => (eq x hx z hz).symm)
      rw [u] at t
      rw [v] at s
      omega

def tally (L : List (Marks n)) (side : Marks n → List (V n)) :=
  (L.map fun r => (side r).length).sum

theorem mark_sum (no : ¬ Goal G M) (L : List (Marks n))
    (h : ∀ r ∈ L, Conflict G M r) :
    tally L Marks.left + tally L Marks.right ≤ 2*L.length := by
  induction L with
  | nil => simp [tally]
  | cons r rs ih =>
    have t := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have u := mark_bound no r (h r (by simp))
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

def Shared (G : Graph n) (f : Edge n) := ∃ x, G.adj f.1 x ∧ G.adj f.2 x
def IsBridge (G : Graph n) (C : Trace n) (f : Edge n) :=
  ∀ P, Path (Minus G [f]) f.1 f.2 P → ¬ Apart P.v C.v

/- The r=2 part of the two boundary inequalities. A singleton segment
   contributes at most one point per side, and a double segment only
   contributes on its own side. Equality forces balance. -/
structure BridgeTally (G : Graph n) (f : Edge n) (q : Nat) where
  red : Nat
  blue : Nat
  other : Nat
  total : q = red + blue + other
  positive : 0 < red
  redCut : q ≤ 2*red + other
  blueCut : q ≤ 2*blue + other
  common : 0 < other → q = 2*red + other → q = 2*blue + other → Shared G f

theorem balanced {q : Nat} (t : BridgeTally G f q) (no : ¬ Shared G f) :
    t.red = t.blue ∧ t.other = 0 ∧ q = 2*t.red := by
  have a := t.total
  have b := t.redCut
  have c := t.blueCut
  have z : ¬ 0 < t.other := fun h => no (t.common h (by omega) (by omega))
  omega

/- Remaining structural inputs. No bridge or coloring is assumed unconditionally. -/
structure Segments (G : Graph n) (M : Matching n) (C : Trace n) (f : Edge n) : Prop where
  block : IsBridge G C f ∨ Shared G f
  count : IsBridge G C f → Nonempty (BridgeTally G f (score C M))
  both : (∃ x, Attach G M C x f.1) ∧ (∃ y, Attach G M C y f.2)
  types : IsBridge G C f → ∀ x, C.v x →
    (Attach G M C x f.1 ∨ Attach G M C x f.2) ∧
    (Attach G M C x f.1 → Attach G M C x f.2 → Shared G f) ∧
    (Attach G M C x f.1 → TwoAttachments G M C x f.1 ∨ Shared G f) ∧
    (Attach G M C x f.2 → TwoAttachments G M C x f.2 ∨ Shared G f)

theorem segment_self (h : C.v x) : OnSegment G M C x x := ⟨h,h,_,.one x⟩
theorem attach_on {t : V n} (h : Attach G M C x t) : C.v x := by
  obtain ⟨_,h,_⟩ := h
  exact h.1

theorem corollary47 (s : Segments G M C f) (no : ¬ Shared G f) :
    Nonempty (Profile G M C f) := by
  obtain ⟨t⟩ := s.count (s.block.resolve_right no)
  have eq := (balanced t no).2.2
  have types := s.types (s.block.resolve_right no)
  let col : Colors C := {
    red := fun x => Attach G M C x f.1
    blue := fun x => Attach G M C x f.2
    apart := fun x a b => no ((types x (attach_on a)).2.1 a b)
    part := fun x => ⟨fun hx => (types x hx).1,fun h => h.elim attach_on attach_on⟩
    left := s.both.1
    right := s.both.2 }
  exact ⟨⟨col,⟨t.red,t.positive,eq⟩,fun _ => Iff.rfl,fun _ => Iff.rfl,
    fun x h => ((types x (attach_on h)).2.2.1 h).resolve_right no,
    fun x h => ((types x (attach_on h)).2.2.2 h).resolve_right no,
    fun x h e => ⟨x,segment_self h,e⟩,fun x h e => ⟨x,segment_self h,e⟩,
    s.block.resolve_right no⟩⟩

/- On each side the two changed segments include a common one.
   If the other changed segment has a single label, d−1 segments lose
   their marks and the other labels supply at least d double marks. -/
def Distribution (L : List (Marks n)) (side : Marks n → List (V n)) :=
  ∃ singles doubles lost, L.length = singles + doubles + lost ∧
    tally L side = singles + 2*doubles ∧
    ((lost = 0 ∧ 2 ≤ doubles) ∨ ∃ d, lost + 1 = d ∧ d ≤ doubles)

theorem mark_lower {L : List (Marks n)} {side : Marks n → List (V n)}
    (dist : Distribution L side) : L.length + 1 ≤ tally L side := by
  obtain ⟨singles,doubles,lost,l,t,h⟩ := dist
  rcases h with h|⟨d,u,v⟩ <;> omega

def MarkWitness (G : Graph n) (M : Matching n) (q : Nat) :=
  ∃ L : List (Marks n), L.length = q-2 ∧ (∀ r ∈ L, Conflict G M r) ∧
    Distribution L Marks.left ∧ Distribution L Marks.right

theorem no_common_of_witness (no : ¬ Goal G M) {q : Nat} (lo : 2 ≤ q)
    (h : Shared G f → Nonempty (Ring G M) ∨ MarkWitness G M q) : ¬ Shared G f := by
  intro sh
  rcases h sh with r|⟨L,l,u,v,w⟩
  · obtain ⟨r⟩ := r
    exact no (ring_cycle r)
  · have := mark_sum no L u
    rw [l] at this
    have a := mark_lower v
    have b := mark_lower w
    exact retained_marks lo (by omega : q-1 ≤ tally L Marks.left) (by omega : q-1 ≤ tally L Marks.right) this

def Structure45 : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C →
    f ∈ M → ¬ C.e f → (∀ g ∈ M, ¬ C.e g → g = f) → Segments G M C f

def Comparison46 : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C →
    f ∈ M → ¬ C.e f → (∀ g ∈ M, ¬ C.e g → g = f) → Segments G M C f →
    Shared G f → Nonempty (Ring G M) ∨ MarkWitness G M (score C M)

theorem derive_profile (s : Structure45) (comp : Comparison46) : BridgeProfile := by
  intro n G M C f h k mx b m miss uniq
  have t := s h k mx b m miss uniq
  have l := b.2.2.1
  exact corollary47 t (no_common_of_witness mx.1 (by omega : 2 ≤ score C M)
    (comp h k mx b m miss uniq t))
end LW
