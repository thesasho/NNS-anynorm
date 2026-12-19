import NormANN.Source.Proof.Scalar

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

def normalized (u : Nat) (X Y : Coords d w) : Point w d :=
  fun i => scale (factor (word w w) u 32) (difference (word w w) X Y i)

def multiplier (w u : Nat) := word w 16 * factor (word w w) u 19

theorem subtract_scale (s v : Word w) (x y : Digits w) :
    combination x y s (0-v) = scale s x - scale v y := by
  funext i
  simp [combination,scale,BitVec.neg_mul,BitVec.sub_eq_add_neg]

def wordWork (u : Nat) := 5600 + 23200*u

theorem word_run (lib : Library c.p) (h : Arena c p) (room : 61 ≤ free) (cap : Cap w u)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (ha : View c m (p+14) a)
    (hb : View c m (p+19) (scale (multiplier w u) a)) (i : Fin d) (level : Nat) (v : SmallVec w d) :
    ∃ t, Returns c free objectiveWord [word w (p+14),word w (p+24),word w (p+19),word w x,
        word w y,word w i.val,word w w,word w u,word w level,v i,multiplier w u] m
      (Wide.args (word w w) u level (normalized u X Y) a v i) t (wordWork u) 61 ∧
      Keeps m t (tempLive p) := by
  have o := h.out 24 (by decide)
  obtain ⟨s,run,dx,keep⟩ := Distance.diff_run (free := free-15) lib.distance h (by omega) hx hy i
  let width := word w w
  let weight := v i * Wide.power width (word w level)
  let z := normalized u X Y i
  let b := scale (multiplier w u) z - scale weight a
  let s₁ := save (p+24) z s
  let s₂ := save (p+24) b s₁
  let s₃ := save (p+24) (scale (factor width u 31) b) s₂
  have sep : ∀ i, tempLive p i → i < p+24 ∨ p+24+5 ≤ i := by unfold tempLive; omega
  have keep₁ : Keeps m s₁ (tempLive p) := keep.save o sep
  have keep₃ : Keeps m s₃ (tempLive p) := (keep₁.save o sep).save o sep
  have scaled : View c s₁ (p+24) z := saved o
  have diff : View c s₂ (p+24) b := saved o
  have num : View c s₃ (p+24) (scale (factor width u 31) b) := saved o
  have den := keep₃.view hb (by unfold tempLive; omega)
  have lin := linear_run (free := free-16) (multiplier w u) (0-weight) h.width o scaled
    (keep₁.view ha (by unfold tempLive; omega)) (.inl rfl) (.inr (.inr (by omega)))
  rw [subtract_scale] at lin
  have div := div_run (bits := 32*u) (free := free-12) lib.arith h.width (by omega)
    num den (by have := cap.bits; omega)
  refine ⟨s₃,?_,keep₃⟩
  apply Run.weaken
  · invoke_fn lib.diffFn from_lib lib with_frame 15 using run
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    invoke_fn lib.linear from_lib lib with_frame 16 using
      (scale_run (factor width u 32) h.width o dx (.inl rfl))
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    iterate 2 run_pure
    invoke_fn lib.linear from_lib lib with_frame 16 using lin
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    invoke_fn lib.linear from_lib lib with_frame 16 using
      (scale_run (factor width u 31) h.width o diff (.inl rfl))
    run_math (word_mul _ _)
    invoke_fn lib.divFn from_lib lib with_frame 12 using div
    exact Run.pure (.ret rfl)
  · simp only [Compiler.primitive,Compiler.spill,Compiler.arguments,Compiler.atom,Compiler.epilogue,
      List.length_append,List.length_nil,List.length_cons,wordWork]
    omega
  all_goals decide

end NormANN.Source.Objective
