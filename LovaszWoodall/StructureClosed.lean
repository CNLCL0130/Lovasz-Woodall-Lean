import LovaszWoodall.Bridge45
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n}
  {a b x : V n}

theorem shared_on_cycle (br : IsBridge G C f) (off : ¬ C.v f.1 ∧ ¬ C.v f.2)
    (e : G.adj f.1 x) (d : G.adj f.2 x) (adj : G.adj f.1 f.2) : C.v x := by
  have l : f.1 ≠ x := fun eq => G.ir x (eq ▸ e)
  have r : f.2 ≠ x := fun eq => G.ir x (eq ▸ d)
  have ne : f.1 ≠ f.2 := fun eq => G.ir f.2 (eq ▸ adj)
  have p : Minus G [f] f.1 x := by
    refine ⟨e,?_⟩
    intro i m; rw [List.mem_singleton.mp m]
    exact fun h => h.elim (fun j => r j.2) (fun j => l j.1)
  have q : Minus G [f] x f.2 := by
    refine ⟨G.sym d,?_⟩
    intro i m; rw [List.mem_singleton.mp m]
    exact fun h => h.elim (fun j => l j.1) (fun j => r j.2)
  have s : Apart (point f.1).v (point x).v :=
    fun i m k => l ((show i=f.1 from m).symm.trans (show i=x from k))
  have t : Apart (glue (point f.1) (point x) f.1 x).v (point f.2).v := by
    intro i m k
    have eq : i=f.2 := k
    subst i
    exact Or.elim m (Ne.symm ne) r
  apply Classical.byContradiction
  intro no
  apply br _ (((Path.one _).join (.one _) p s).join (.one _) q t)
  intro i m h
  rcases (show (i=f.1 ∨ i=x) ∨ i=f.2 from m) with (eq|eq)|eq
  · exact off.1 (eq ▸ h)
  · exact no (eq ▸ h)
  exact off.2 (eq ▸ h)

theorem endpoint_verified : EndpointBalance := by
  intro n G M h k mx u _
  have no : ¬ Shared G u.edge := by
    rintro ⟨x,l,r⟩
    have m := shared_on_cycle u.pr.bridge u.off l r (h.mat.1 _ u.inside)
    exact u.pr.col.apart x (u.pr.redNeighbors x m l) (u.pr.blueNeighbors x m r)
  obtain ⟨L⟩ := border_verified h k mx u.best u.inside
    ⟨u.best.1,u.best.2.1,u.missed,fun i m e =>
      Classical.byContradiction (fun d => e (u.rest i m d))⟩ no
  exact border_balance L h mx no

namespace Block.Scene
open HopOne Classical
variable {S : Scene n} {L : List (Cell S)} {T : Allocation S L}

theorem Tight.bridge_pair (t : Tight S L T) (br : IsBridge S.G S.C S.f) :
    S.Pair S.f.1 S.f.2 := by
  refine ⟨S.core.1.left,S.core.1.right,S.ne,?_⟩
  intro z m
  by_cases l : z=S.f.1
  · exact .inl l
  right
  apply Classical.byContradiction
  intro r
  exact S.core.1.off z m (shared_on_cycle br ((S.o.2.1 S.f S.mf).resolve_left S.o.2.2.1)
    (t.clique _ _ S.core.1.left m (Ne.symm l)) (t.clique _ _ S.core.1.right m (Ne.symm r))
    (S.h.mat.1 _ S.mf))

theorem Tight.empty (t : Tight S L T) (many : 3 ≤ (enum S.D).length)
    (da : S.D a) (m : S.area a x) : False := by
  have := t.size a da
  have := S.one
  have := S.k
  have := area_bound da m
  omega

theorem Tight.seed_only (t : Tight S L T) (many : 3 ≤ (enum S.D).length)
    (da : S.D a) (m : S.marks a x) : S.G.adj a x := by
  obtain ⟨k,m⟩ := m
  have e : S.seed a x := by
    induction k with
    | zero => exact m
    | succ k ih =>
      rcases (show S.board.layer (S.seed a) k x ∨ S.C.v x ∧
          ∃ v, S.board.mid (S.board.layer (S.seed a) k) v ∧ S.board.Jump x v from m)
          with h|⟨_,v,u,_⟩
      · exact ih h
      have l : S.inside a v := Board.mid_mono u (fun _ h => ⟨_,h⟩)
      exact (t.empty many da (x:=v) (.inr (.inl l))).elim
  rcases e.2 with d|⟨z,w,_⟩
  · exact d
  exact (t.empty many da (x:=z) (.inl w)).elim

theorem Tight.pair_of_two (two : (enum S.D).length=2) : S.Pair S.f.1 S.f.2 := by
  have h := perm_of_inclusion (L:=[S.f.1,S.f.2]) (R:=enum S.D)
    (by simp [S.ne]) (by simp [S.core.1.left,S.core.1.right]) (by simp [two])
  exact ⟨S.core.1.left,S.core.1.right,S.ne,fun i m => by simpa using h.mem_iff.mpr (mem.mpr m)⟩

theorem Tight.adj (t : Tight S L T) (da : S.D a) (m : S.rim a x) : S.G.adj a x := by
  by_cases k : 3 ≤ (enum S.D).length
  · exact t.seed_only k da m.1
  have := S.two
  have p := Tight.pair_of_two (S:=S) (by omega)
  rcases p.2.2.2 a da with eq|eq
  · subst a; exact t.rim_adj p (.inl ⟨rfl,rfl⟩) m
  subst a; exact t.rim_adj p.flip (.inr ⟨rfl,rfl⟩) m

theorem Tight.attached (t : Tight S L T) (da : S.D a) : ∃ x, Attach S.G S.M S.C x a := by
  obtain ⟨r,_,i,j,_,_,_,m,_⟩ := T.occurrence a (t.names a da)
  exact ⟨i,i,segment_self (marked m.1),t.adj da m⟩

theorem Tight.tally (t : Tight S L T) (br : IsBridge S.G S.C S.f) :
    Nonempty (BridgeTally S.G S.f (score S.C S.M)) := by
  have p := t.bridge_pair br
  let d := (T.names.filter (· == S.f.1)).length
  have pos : 0 < d := List.length_pos_of_mem (a:=S.f.1) (by simp [t.names _ p.1])
  have h := (t.perm _ p.1).length_eq
  rw [t.size _ p.1,p.length,List.length_append,T.times] at h
  have eq : score S.C S.M = 2*d+T.common.length := by unfold d; omega
  refine ⟨⟨d,d,T.common.length,by omega,pos,by omega,by omega,?_⟩⟩
  intro l _ _
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos l
  have r : ∀ a, S.D a → S.rim a i := fun a da =>
    mem.mp ((t.perm a da).mem_iff.mpr (List.mem_append.mpr (.inr m)))
  exact ⟨_,t.adj p.1 (r _ p.1),t.adj p.2.1 (r _ p.2.1)⟩

theorem scene_segments (S : Scene n) : Segments S.G S.M S.C S.f := by
  by_cases no : ¬ Shared S.G S.f
  · obtain ⟨B⟩ := S.make_borders no
    exact B.segments S.h S.k S.mx S.best S.mf S.o no
  have sh := Classical.byContradiction no
  obtain ⟨L,len,all,_⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  have t := tight T len all
  refine ⟨.inr sh,t.tally,⟨t.attached S.core.1.left,t.attached S.core.1.right⟩,?_⟩
  intro br x hx
  refine ⟨?_,fun _ _ => sh,fun _ => .inr sh,fun _ => .inr sh⟩
  have p := t.bridge_pair br
  obtain ⟨r,m,v⟩ := all x hx
  by_cases big : Big S r
  · obtain ⟨a,d,i,_,_,vi,_,z,_⟩ := big
    have h : Attach S.G S.M S.C x a := ⟨i,r.seg S.o.1 v vi,t.adj d z⟩
    rcases p.2.2.2 _ d with e|e <;> subst a
    · exact .inl h
    exact .inr h
  obtain ⟨i,l,vi⟩ := T.single r m big
  have z := (t.perm _ p.1).mem_iff.mpr (List.mem_append.mpr (.inr l))
  exact .inl ⟨i,r.seg S.o.1 v vi,t.adj p.1 (mem.mp z)⟩
end Block.Scene

theorem structure_verified : Structure45 := by
  intro n G M C f h k mx b mf m u
  obtain ⟨l,r⟩ := (b.2.1 f mf).resolve_left m
  obtain ⟨D,d⟩ := Block.maximal (h.mat.1 _ mf) l r
  exact Block.Scene.scene_segments ⟨G,M,C,f,D,h,k,mx,b,mf,⟨b.1,b.2.1,m,u⟩,d⟩

theorem main_reduced (red : RemainingReduction) (comp : ShortComparison46) : Thm13 :=
  main_partial red structure_verified comp endpoint_verified

theorem result_reduced (kawa : Kawarabayashi) (red : RemainingReduction)
    (comp : ShortComparison46) : LovaszWoodall :=
  result_partial kawa red structure_verified comp endpoint_verified
#print axioms endpoint_verified
#print axioms structure_verified
#print axioms result_reduced
end LW
