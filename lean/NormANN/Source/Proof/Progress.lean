import NormANN.Source.Proof.Fork

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

/-- The head word is a pointer to a future record. It is never a stack address. -/
structure Queued (c : Context d w) (p : Nat) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (m : DataMemory w) (X : Group n) (a src dst j next : Nat) : Prop
    extends Task c p S N P m X a src dst where
  job : Asm.Job (Codec.raw m) a src dst X.card j next

def Traversal (c : Context d w) (p free : Nat) (m : DataMemory w) (head : Nat)
    (t : DataMemory w) (time : Nat) :=
  ∃ k, Returns c free growFn [word w p,word w head] m 0 t time 304 k

def Progress (c : Context d w) (p free : Nat) (m : DataMemory w) (a : Nat)
    (t : DataMemory w) (next time : Nat) :=
  ∀ ⦃v l⦄, Traversal c p free t next v l → Traversal c p free m a v (time+l)

def BuiltFrom (head : Nat) (c : Context d w) (p free : Nat) (m : DataMemory w) (S : Setup d)
    (hw : 10*digits d S.k ≤ w) (tree : S.Tree n) (a src dst sz next time : Nat) :=
  ∃ t, Progress c p free m head t next time ∧ Changes p d m t (footprint d S.k a src dst sz) ∧
    Asm.Placed (Codec.raw t) S hw (a+capacity d S.k sz) n a tree

abbrev Built (c : Context d w) (p free : Nat) (m : DataMemory w) (S : Setup d)
    (hw : 10*digits d S.k ≤ w) (tree : S.Tree n) (a src dst sz next time : Nat) :=
  BuiltFrom a c p free m S hw tree a src dst sz next time

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

variable {j next mid time time' : Nat} {tree : S.Tree n}

theorem Progress.trans (h : Progress c p free m a t mid time)
    (g : Progress c p free t mid u next time') :
    Progress c p free m a u next (time+time') := by
  intro v l hv
  rw [add_assoc]
  exact h (g hv)

theorem Progress.weaken (h : Progress c p free m a t next time) (le : time ≤ time') :
    Progress c p free m a t next time' := by
  intro v l hv
  obtain ⟨k,run⟩ := h hv
  exact ⟨k,run.weaken (Nat.add_le_add_right le l) le_rfl rfl⟩

theorem Progress.one (lib : Trees c.p) (h : Task c p S N P m X a src dst) (room : 304 ≤ free)
    (step : Returns c (free-17) processFn [word w p,word w a] m (word w next) t time 287 k) :
    Progress c p free m a t next (time+40) := by
  have := h.arena.fit
  have := h.zone.pos
  have := h.zone.endAt
  have := h.keep
  have := h.fit
  have ne : (word w a != 0) = true :=
    bne_iff_ne.mpr ((word_eq_iff_of_lt (by omega : a < modulus w)
      (by omega : 0 < modulus w)).not.mpr (by omega))
  rintro v l ⟨j,tail⟩
  refine ⟨k+j,?_⟩
  apply Run.weaken
  · apply Run.again
    · exact congrArg Except.ok ne
    · exact Run.call lib.process (by rw [lib.id]; decide) rfl rfl (by change 17 ≤ _; omega) step rfl
    exact tail
  · run_cost
  · decide
  · rfl

theorem traversal_end (m : DataMemory w) : Traversal c p free m 0 m 16 := by
  refine ⟨0,?_⟩
  apply Run.weaken
  · apply Run.seq
    · exact Run.pure (.whileFalse (by change Except.ok ((0 : Word w) != 0) = _; simp))
    exact Run.pure (.ret rfl)
  all_goals decide

theorem Built.weaken (h : Built c p free m S hw tree a src dst sz next time) (le : time ≤ time') :
    Built c p free m S hw tree a src dst sz next time' := by
  obtain ⟨t,hr,hv⟩ := h; exact ⟨t,hr.weaken le,hv⟩

theorem Built.prepend (h : BuiltFrom mid c p free t S hw tree a src dst sz next time')
    (hp : Progress c p free m a t mid time)
    (hg : Changes p d m t (footprint d S.k a src dst sz)) :
    Built c p free m S hw tree a src dst sz next (time+time') := by
  obtain ⟨v,run,f,e⟩ := h
  exact ⟨v,hp.trans run,hg.trans f,e⟩

theorem Builder.subtree (h : Builder c p S N P m) (zone : Zone n d S.k a src dst sz)
    (g : Changes p d m t (footprint d S.k a src dst sz)) : Builder c p S N P t := by
  apply h.after g
  intro i hi
  have := zone.endAt
  have := zone.seg.end1
  have := zone.seg.end2
  exact ⟨Nat.le_of_not_gt (fun lt => zone.exclude i lt hi),by unfold footprint span Asm.arena at *; omega⟩

theorem patch_sub : ∀ i, patch d k a dst sz i → footprint d k a src dst sz i := by
  have := Asm.cap_ge d k sz
  unfold footprint patch span
  omega

end NormANN.Source.Build
