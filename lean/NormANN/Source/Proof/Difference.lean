import NormANN.Source.Proof.Arena
import NormANN.Source.Algorithm.Distance

namespace NormANN.Source.Distance
open WordRam RamLang Port Arithmetic Wide

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def diffFn := Algorithm.distance.functions[14]'(by decide)
def scanFn := Algorithm.distance.functions[15]'(by decide)
def fillFn := Algorithm.distance.functions[16]'(by decide)
def measureFn := Algorithm.distance.functions[17]'(by decide)
def checkFn := Algorithm.distance.functions[18]'(by decide)
def normalizeFn := Algorithm.distance.functions[19]'(by decide)

structure Library (p : Port.Program) : Prop extends arith : Arithmetic.Library p where
  diffFn : p.table.functions[14]? = some Distance.diffFn
  scanFn : p.table.functions[15]? = some Distance.scanFn
  fillFn : p.table.functions[16]? = some Distance.fillFn
  measureFn : p.table.functions[17]? = some Distance.measureFn
  checkFn : p.table.functions[18]? = some Distance.checkFn
  normalizeFn : p.table.functions[19]? = some Distance.normalizeFn

abbrev Coords (d w : Nat) := Fin d → Fin 4 → Word w

structure PointAt (p : Nat) (m : DataMemory w) (x : Nat) (X : Coords d w) : Prop where
  below : x+4*d ≤ p-4*d
  get : ∀ i j, m (word w (x+4*i.val+j.val)) = X i j

def tempLive (p i : Nat) := i < p+24 ∨ p+34 ≤ i
def scanLive (p i : Nat) := (i < p+14 ∨ p+19 ≤ i) ∧ tempLive p i
def gridLive (p d i : Nat) := (i < p-d ∨ p ≤ i) ∧ tempLive p i
def live (p d i : Nat) := (i < p-d ∨ p ≤ i) ∧ (i < p+14 ∨ p+34 ≤ i)

variable {c : Context d w} {p x y free : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

theorem PointAt.after {P : Nat → Prop} (hx : PointAt p m x X) (h : Keeps m t P)
    (sep : ∀ i, i < p-4*d → P i) (fit : p ≤ modulus w) : PointAt p t x X := by
  have := hx.below
  exact ⟨hx.below,fun i j => (h _ (by omega) (sep _ (by omega))).trans (hx.get i j)⟩

theorem diff_run (lib : Library c.p) (h : Arena c p) (room : 46 ≤ free)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (i : Fin d) :
    ∃ t, Returns c free diffFn [word w (p+24),word w x,word w y,word w i.val,word w w] m
      (word w (p+24)) t 2200 46 ∧
      View c t (p+24) (difference (word w w) X Y i) ∧ Keeps m t (tempLive p) := by
  have := h.fit
  have := hx.below
  have := hy.below
  have o := h.out 24 (by decide)
  have r := h.out 29 (by decide)
  let a := input (word w w) (X i)
  let b := input (word w w) (Y i)
  let s := save (p+24) a m
  let u := save (p+29) b s
  have left := input_run (c := c) (free := free-15) lib.arith h.width (by omega) o
    (h.slice (x := x+4*i.val) (by omega)) (X i) (hx.get i)
  have right := input_run (c := c) (free := free-15) (m := s) lib.arith h.width (by omega) r
    (h.slice (x := y+4*i.val) (by omega)) (Y i) (fun j => by
      unfold s
      rw [save_frame o _ (by rw [word_toNat_of_lt (by omega)]; omega),hy.get])
  have ha : View c u (p+24) a := (saved o).after r (by omega)
  have hb : View c u (p+29) b := saved r
  refine ⟨save (p+24) (a-b) u,?_,saved o,?_⟩
  · apply Run.weaken
    · run_math (word_mul _ _)
      run_math (word_add _ _)
      run_math (word_add _ _)
      invoke_fn lib.inputFn from_lib lib with_frame 15 using left
      run_math (word_add _ _)
      invoke_fn lib.inputFn from_lib lib with_frame 15 using right
      run_pure
      invoke_fn lib.linear from_lib lib with_frame 16 using
        (sub_run h.width o ha hb (.inl rfl) (.inr (.inl le_rfl)))
      exact Run.pure (.ret rfl)
    all_goals decide
  · apply Keeps.save _ o (by unfold tempLive; omega)
    apply Keeps.save _ r (by unfold tempLive; omega)
    exact (Keeps.refl m).save o (by unfold tempLive; omega)

end NormANN.Source.Distance
