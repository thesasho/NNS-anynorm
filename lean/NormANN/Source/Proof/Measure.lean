import NormANN.Source.Proof.Scan
import NormANN.Source.Proof.Fill
import NormANN.Source.Proof.Context

namespace NormANN.Source.Distance
open WordRam RamLang Port Arithmetic Wide

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

/-- The five fields used by the distance library. -/
structure Params (d u B R p : Nat) (m : DataMemory w) : Prop where
  dim : m (word w (p+1)) = word w d
  precision : m (word w (p+3)) = word w B
  width : m (word w (p+4)) = word w w
  digits : m (word w (p+7)) = word w u
  radius : m (word w (p+13)) = word w R

theorem params {s : Shape} {m : DataMemory s.w} (h : Sizing.Ready s p m) :
    Params s.d (digits s.d s.k) s.B (radius s.d s.k) p m :=
  ⟨by rw [←word_add]; exact h.d,by rw [←word_add]; exact h.B,
   by rw [←word_add]; exact h.width,h.derived ⟨2,by simp [Sizing.fields]⟩,h.derived ⟨8,by simp [Sizing.fields]⟩⟩

def measureWork (d u : Nat) := 2000+4706*d+fillWork d (32*u)

def GridOK (c : Context d w) (u B R : Nat) (X Y : Coords d w) :=
  ValidCall c.e.oracle (32*u) (words (word w w) (32*u) (difference (word w w) X Y)
    (scan (word w w) (difference (word w w) X Y) (initial (word w w) (word w B) (word w R))))

variable {c : Context d w} {p x y free : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

theorem measure_run (lib : Library c.p) (h : Arena c p) (room : 77 ≤ free)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (hp : Params d u B R p m)
    (bits : c.e.bits = 32*u) (hb : 32*u+2 ≤ w) (valid : GridOK c u B R X Y) :
    ∃ t, Returns c free measureFn [word w p,word w x,word w y] m
      (word w (p+14)) t (measureWork d u) 77 1 ∧
      View c t (p+14) (Wide.dist (word w w) (word w B) (word w R) u c.e.oracle
        (difference (word w w) X Y)) ∧
      View c t (p+19) (Wide.anchor (word w w) (word w B) (word w R) u) ∧ Keeps m t (live p d) := by
  have := h.fit
  have := h.protect
  have fit : p ≤ modulus w := by omega
  have o := h.out 14 (by decide)
  have r := h.out 19 (by decide)
  let width := word w w
  let factor := Wide.power width (word w (32*u))
  let start := initial width (word w B) (word w R)
  let base := Wide.anchor width (word w B) (word w R) u
  let s := save (p+14) (scaleInput width (word w B)) m
  let t := save (p+14) start s
  let z := save (p+19) base t
  have unit : View c s (p+14) (scaleInput width (word w B)) := saved o
  have init : View c t (p+14) start := saved o
  have anchorAt : View c z (p+19) base := saved r
  have unchanged : Keeps m z (live p d) := by
    apply Keeps.save _ r (by unfold live; omega)
    apply Keeps.save _ o (by unfold live; omega)
    exact (Keeps.refl m).save o (by unfold live; omega)
  have sep : ∀ i, i < p-4*d → live p d i := by unfold live; omega
  obtain ⟨m₁,run₁,den,frame₁⟩ := scan_run (free := free-12) lib h (by omega)
    (hx.after unchanged sep fit) (hy.after unchanged sep fit) (init.after r (by omega))
  have keep₁ := unchanged.trans (frame₁.mono (by unfold live scanLive tempLive; omega))
  obtain ⟨m₂,run₂,buffer,frame₂⟩ := fill_run (free := free-16) lib h (by omega)
    (hx.after keep₁ sep fit) (hy.after keep₁ sep fit) den hb
  have keep₂ := keep₁.trans (frame₂.mono (by unfold live gridLive tempLive; omega))
  have den₂ := frame₂.view den (by unfold gridLive tempLive; omega)
  have anchor₂ := frame₂.view (frame₁.view anchorAt (by unfold scanLive tempLive; omega))
    (by unfold gridLive tempLive; omega)
  obtain ⟨ok,eq⟩ := h.port bits valid buffer
  let value := reply c.e m₂ (word w (p-d)) + word w d + 1
  have out := scale_run (free := free-16) value h.width o den₂ (.inl rfl)
  let result := Wide.dist width (word w B) (word w R) u c.e.oracle (difference width X Y)
  refine ⟨save (p+14) result m₂,?_,saved o,anchor₂.after o (by omega),
    keep₂.save o (by unfold live; omega)⟩
  have read (i : Nat) (hi : i < 14) : Readable c (word w (p+i)) := h.read (by omega)
  have radius₀ : s (word w (p+13)) = word w R := by
    unfold s
    rw [save_frame o _ (by rw [word_toNat_of_lt (by omega)]; omega),hp.radius]
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (read 1 (by decide)) eqn hp.dim
    run_math (word_add _ _)
    run_read (read 4 (by decide)) eqn hp.width
    run_math (word_add _ _)
    run_read (read 7 (by decide)) eqn hp.digits
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    iterate 4 run_math (word_add _ _)
    run_read (read 3 (by decide)) eqn hp.precision
    invoke_fn lib.unitFn from_lib lib with_frame 8 using
      (unit_run (free := free-8) lib.arith o (by omega) _)
    run_math (word_add _ _)
    run_read (read 13 (by decide)) eqn radius₀
    invoke_fn lib.linear from_lib lib with_frame 16 using
      (scale_run _ h.width o unit (.inl rfl))
    invoke_fn lib.linear from_lib lib with_frame 16 using
      (scale_run factor h.width r init (.inr (.inr le_rfl)))
    invoke_fn lib.scanFn from_lib lib with_frame 12 using run₁
    run_math (word_sub p d (by omega) (by omega))
    invoke_fn lib.fillFn from_lib lib with_frame 16 using run₂
    run_locals
    apply Run.seq
    · exact Run.norm lib.id rfl (by omega) ok rfl rfl
    run_pure
    run_pure
    invoke_fn lib.linear from_lib lib with_frame 16 using out
    unfold value
    rw [eq]
    exact Run.pure (.ret rfl)
  · simp only [Compiler.primitive,Compiler.spill,Compiler.arguments,Compiler.atom,Compiler.epilogue,
      List.length_append,List.length_nil,List.length_cons,normBodyWork,measureWork]
    simp only [Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
    linarith only [Nat.zero_le d]
  all_goals decide

end NormANN.Source.Distance
