import NormANN.WordGrid
namespace NormANN.Wide
open WordRam IntMap

def port (a : Tuple d → ℤ) (args : Fin d → Word w) : Word w :=
  BitVec.ofInt w (a (fun i => (args i).toInt))

def ValidCall (a : Tuple d → ℤ) (b : ℕ) (args : Fin d → Word w) :=
  let x := fun i => (args i).toInt
  InBox b x ∧ (port a args).toInt = a x

variable {a : Tuple d → ℤ} {N : John d} {R : ℕ}

theorem Cap.reply (h : Cap w u) (ha : Accurate N (32*u) a) (hd : (d:ℤ) ≤ W u)
    {z : Tuple d} (hz : InBox (32*u) z) :
    |a z| ≤ W u^34 ∧ |a z + d + 1| ≤ W u^34 := by
  obtain ⟨lo,hi⟩ := oracle_range ha hz
  rw [← powW] at hi
  have he := h.base
  have ht : (d:ℤ)*W u^32 ≤ W u^33 := (mul_le_mul_of_nonneg_right hd
    (pow_nonneg (Wpos _).le 32)).trans (pow_succ' (W u) 32).symm.le
  have hw : W u ≤ W u^33 := by simpa using! pow_le_pow_right₀ (inc u) (by decide : 1 ≤ 33)
  have hm := mul_le_mul_of_nonneg_right he (pow_nonneg (Wpos u).le 33)
  rw [← pow_succ'] at hm
  norm_num only [Nat.reduceAdd] at hm
  constructor <;> rw [abs_le] <;> constructor <;> omega

theorem Cap.port_ok (h : Cap w u) (ha : Accurate N (32*u) a) (hd : (d:ℤ) ≤ W u)
    {z : Tuple d} (hz : InBox (32*u) z) {args : Fin d → Word w}
    (he : ∀ i, args i = BitVec.ofInt w (z i)) :
    ValidCall a (32*u) args ∧ port a args = BitVec.ofInt w (a z) := by
  have hx : (fun i => (args i).toInt) = z := by
    funext i
    rw [he]
    exact h.signed (by decide : 32 ≤ 256) (by rw [powW]; exact hz i)
  simp only [ValidCall,port,hx]
  exact ⟨⟨hz,h.signed (by decide) (h.reply ha hd hz).1⟩,trivial⟩

def dist (width bw r : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d) :=
  let den := scan width x (initial width bw r)
  let b := port a (words width (32*u) x den)
  scale (b + word w d + 1) den

def anchor (width bw r : Word w) (u : ℕ) :=
  scale (power width (word w (32*u))) (initial width bw r)

def normal (width bw r : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d) :=
  maxWord width (anchor width bw r u) (dist width bw r u a x)

def test (width bw r : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d) (c : Word w) :=
  signTest width (scale c (anchor width bw r u) - dist width bw r u a x)

variable {x : Point w d} {z : Tuple d}
theorem distance (h : Cap w u) (ha : Accurate N (32*u) a) (hd : (d:ℤ) ≤ W u)
    (hx : ∀ i, Rep u 2 (x i) (z i)) (hB : B ≤ w)
    (hr : |(R:ℤ)| ≤ W u^5) (hp : 0 < R) :
    ValidCall a (32*u) (words (word w w) (32*u) x (scan (word w w) x
      (initial (word w w) (word w B) (word w R)))) ∧
    Rep u 40 (dist (word w w) (word w B) (word w R) u a x) (distanceNum a (32*u) B R z) := by
  have hs : 0 < scaleNum B R z := lt_of_lt_of_le (by positivity : 0 < 2^B*R) (le_max_left _ _)
  have hm : maxAbs z ≤ scaleNum B R z := le_max_right _ _
  have hh := scan_scale hx h hB hr
  have hg := grid_valid (32*u) z hs hm
  obtain ⟨ok,he⟩ := h.port_ok ha hd hg (words_eq hx h hh hs hm)
  refine ⟨ok,?_⟩
  have hw := hh.times (h.reply ha hd hg).2
  rw [dist,he]
  unfold distanceNum
  rw [BitVec.ofInt_add,BitVec.ofInt_add,BitVec.ofInt_natCast,mul_comm (_+1:ℤ) (_:ℤ)] at hw
  exact hw

theorem anchor_eq (h : Cap w u) (hB : B ≤ w) (hr : |(R:ℤ)| ≤ W u^5) :
    Rep u 38 (anchor (word w w) (word w B) (word w R) u) (2^(32*u)*2^B*R) := by
  rw [anchor,pow_word h,mul_assoc]
  have he := (initial_eq h hB hr).times (y := 2^(32*u))
    (show |(2:ℤ)^(32*u)| ≤ W u^32 by rw [powW,abs_of_pos (by positivity)])
  push_cast at he
  exact he

theorem normal_eq (h : Cap w u) (ha : Accurate N (32*u) a) (hd : (d:ℤ) ≤ W u)
    (hx : ∀ i, Rep u 2 (x i) (z i)) (hB : B ≤ w)
    (hr : |(R:ℤ)| ≤ W u^5) (hp : 0 < R) :
    Rep u 40 (normal (word w w) (word w B) (word w R) u a x) (normalize a (32*u) B R z).2 :=
  ((anchor_eq h hB hr).grow (by decide : 38 ≤ 40)).max
    (distance h ha hd hx hB hr hp).2 h (by decide)

theorem test_eq (h : Cap w u) (ha : Accurate N (32*u) a) (hd : (d:ℤ) ≤ W u)
    (hx : ∀ i, Rep u 2 (x i) (z i)) (hB : B ≤ w)
    (hr : |(R:ℤ)| ≤ W u^5) (hp : 0 < R) {c : ℕ} (hc : c ≤ 5) :
    test (word w w) (word w B) (word w R) u a x (word w c) ↔
      estimate a (32*u) B R z ≤ c*(R:ℝ) := by
  have ht : |(c:ℤ)| ≤ W u^1 := by rw [Nat.abs_cast,pow_one]; have := h.base; omega
  have hb := ((anchor_eq h hB hr).times ht).grow (by decide : 1+38 ≤ 40)
  rw [BitVec.ofInt_natCast] at hb
  erw [test,(distance h ha hd hx hB hr hp).2.le_iff hb h (by decide),estimate,
    div_le_iff₀ (by positivity)]
  norm_cast
  ring_nf

end NormANN.Wide
