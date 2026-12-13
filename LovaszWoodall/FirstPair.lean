import LovaszWoodall.Counts
namespace LW.Multi.Net
open Block Pool Classical
variable {n : Nat} {H : Net n} {a b c d i j x y z u v : V n} {P Q : Trace n}
  {U A B R : Region n} {f g : Edge n}

theorem two_steps (l : H.D a x) (r : H.D b y) (ne : a ≠ b) (off : ¬ H.D a b)
    (e : H.Jump x y) : H.pool.adj a b := by
  have d : Apart (fun i => i=a ∨ i=x) (fun i => i=y ∨ i=b) := by
    rintro i (rfl|rfl) (eq|eq)
    · exact off (eq.symm ▸ dsym r)
    · exact ne eq
    · subst y; exact ne (du (dsym l) (dsym r))
    exact off (eq ▸ l)
  exact ⟨_,(Alt.one (H:=H.pool) l).join (.one (dsym r)) e d⟩

theorem twin_size (H : Net n) (a : V n) :
    card (H.pool.twins a) ≤ H.N.length ∧ (card (H.pool.twins a)=H.N.length →
      ∀ i j, H.D i j → H.pool.twins a i ∨ H.pool.twins a j) :=
  independent_size (fun _ t => node.mp t.1)
    (fun _ _ p q e => private_side p q (edge (H:=H.pool) e))

theorem twin_mates (l : H.D a x) (r : H.D b y) (p : H.pool.twins i a) (q : H.pool.twins i b)
    (ne : x ≠ y) : ¬ H.Jump x y :=
  fun e => private_side p q (two_steps l r
    (fun eq => ne (du (eq ▸ l) r))
    (fun d => private_side p q (edge (H:=H.pool) d)) e)

theorem minimal_closed (_h : H.pool.node a)
    (least : ∀ z, H.pool.node z → H.pool.size a ≤ H.pool.size z)
    (m : H.pool.adj a x) (z : H.pool.node y) (e : H.Jump x y) : H.pool.zone a y := by
  by_cases t : H.pool.adj a y
  · exact .inl t
  have sub := nesting (H:=H.pool) e m t
  have p := perm_of_inclusion (nd (H.pool.adj y)) (R:=enum (H.pool.adj a))
    (fun i h => mem.mpr (sub _ (mem.mp h))) (least y z)
  exact .inr ⟨z,fun i => by simpa using (p.mem_iff (a:=i))⟩

theorem nonmate (conn : KConnected H.G H.N.length) (k : 2 ≤ H.N.length)
    (all : ∀ i, ¬ H.Out i → H.Z i) :
    ∃ x y, H.pool.adj x y ∧ H.Jump x y ∧ ¬ H.D x y := by
  apply Classical.byContradiction
  intro no
  have rule : ∀ i j, H.pool.adj i j → H.Jump i j → H.D i j :=
    fun _ _ t u => Classical.byContradiction (fun h => no ⟨_,_,t,u,h⟩)
  obtain ⟨f,m⟩ := List.exists_mem_of_length_pos (show 0 < H.N.length by omega)
  obtain ⟨a,na,least⟩ := min_nat H.pool.node H.pool.size ⟨f.1,f.2,f,m,.inl ⟨rfl,rfl⟩⟩
  let S := H.pool.adj a
  let T := H.pool.twins a
  have z : H.N.length < card H.Z := by rw [zcard]; omega
  have cover : ∀ i, H.Z i → S i ∨ T i := by
    intro i h
    by_cases e : card T = H.N.length
    · obtain ⟨j,d⟩ := node.mpr h
      rcases (H.twin_size a).2 e _ _ d with l|l
      · exact .inr l
      exact .inl ((l.2 _).mp (edge (H:=H.pool) (dsym d)))
    apply Classical.byContradiction
    intro ni
    obtain ⟨b,d⟩ := id na
    have t := edge (H:=H.pool) d
    have cut' := cut (H:=H) (A:=S) conn (enum T) t
      (fun u => exclusive (mem.mp u) t) (fun u => ni (.inr (mem.mp u))) (fun u => ni (.inl u))
      (fun _ v => edge_out (node.mp (adj_node v))) (edge_out h)
      (fun _ _ m out j n => (minimal_closed na least m (node.mpr (all _ out)) j).resolve_right
        (fun l => n (mem.mpr l)))
    exact e (Nat.le_antisymm (H.twin_size a).1 cut')
  obtain ⟨b,d⟩ := id na
  have t := edge (H:=H.pool) d
  have nt : ¬ T b := fun h => exclusive h t
  have sa : T a := self na
  have eq : card T = H.N.length := by
    have deg := degree (H:=H) (a:=a) conn z (edge_out (node.mp na)) (b::(enum T).erase a)
      (by simp [show a ≠ b from fun e => H.pool.irr _ (e ▸ d),(nd T).not_mem_erase])
      (by
        intro i v e n
        rcases cover i (all _ v) with l|l
        · exact List.mem_cons.mpr (.inl (du (rule _ _ l e) d))
        exact List.mem_cons.mpr (.inr ((List.mem_erase_of_ne n).mpr (mem.mpr l))))
    rw [List.length_cons,List.length_erase_of_mem (mem.mpr sa)] at deg
    have pos := List.length_pos_of_mem (mem.mpr sa)
    exact Nat.le_antisymm (H.twin_size a).1 (by unfold card; omega)
  have deg := degree (H:=H) (a:=b) conn z (edge_out (node.mp (adj_node t))) [a]
    (by simp [show b ≠ a from fun e => H.pool.irr _ (e ▸ d)]) (by
      intro i v e n
      by_cases hi : T i
      · have l := rule i b ((hi.2 _).mpr t) (sym e)
        exact List.mem_singleton.mpr (du (dsym l) (dsym d))
      obtain ⟨j,r⟩ := node.mpr (all _ v)
      have w := ((H.twin_size a).2 eq _ _ r).resolve_left hi
      exact (twin_mates (H:=H) d (dsym r) sa w n.symm e).elim)
  simp at deg; omega
end LW.Multi.Net
