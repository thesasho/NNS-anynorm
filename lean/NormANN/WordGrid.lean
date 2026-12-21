import NormANN.Range
namespace NormANN.Wide
open WordRam IntMap

abbrev Point (w d : ℕ) := Fin d → Digits w

def difference (width : Word w) (x z : Fin d → Fin 4 → Word w) : Point w d :=
  fun i => input width (x i) - input width (z i)

theorem diff_eq (h : Cap w u) (hB : B ≤ w) {x z : Tuple d}
    (hx : InBox (2*B) x) (hz : InBox (2*B) z) (i : Fin d) :
    Rep u 2 (difference (word w w) (fun i => encoded w (x i)) (fun i => encoded w (z i)) i)
      ((x-z) i) :=
  (Rep.coord h ((hx i).trans (pow_le_pow_right₀ (by norm_num) (by omega)))).sub
    (Rep.coord h ((hz i).trans (pow_le_pow_right₀ (by norm_num) (by omega)))) h

def scan (width : Word w) (x : Point w d) (start : Digits w) :=
  (List.finRange d).foldl (fun a i => maxWord width a (absWord width (x i))) start

theorem scan_eq {start : Digits w} {x : Point w d} {z : Tuple d} {s : ℕ}
    (h : Cap w u) (hp : p ≤ 256) (hx : ∀ i, Rep u p (x i) (z i))
    (hs : Rep u p start s) : Rep u p (scan (word w w) x start) (max s (maxAbs z) : ℕ) := by
  have aux (l : List (Fin d)) (b : Digits w) (m : ℕ) (hb : Rep u p b m) :
      Rep u p (l.foldl (fun a i => maxWord (word w w) a (absWord (word w w) (x i))) b)
        (max m (l.toFinset.sup (fun i => (z i).natAbs)) : ℕ) := by
    induction l generalizing b m with
    | nil => simpa using! hb
    | cons i l ih =>
      rw [List.foldl_cons,List.toFinset_cons,Finset.sup_insert]
      erw [← max_assoc]
      apply ih
      rw [Nat.cast_max,Int.natCast_natAbs]
      exact hb.max ((hx i).abs h hp) h hp
  have he : (List.finRange d).toFinset = Finset.univ := by ext; simp
  simpa only [scan,he,maxAbs] using! aux (List.finRange d) start s hs

theorem radius_bound (hd : 1 ≤ d) (hk : 1 ≤ k) :
    |(radius d k:ℤ)| ≤ W (digits d k)^5 := by
  rw [Nat.abs_cast]
  have hs := scale_base hd hk
  have h1 : 2^46 ≤ base d k ^ 2 := by
    unfold base digits
    rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega
  have h2 : k ≤ base d k := by have := hs.par; omega
  have he : radius d k ≤ base d k ^ 5 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul h1 hs.lev) (Nat.pow_le_pow_left h2 2)).trans
      (by exact le_of_eq (by ring))
  unfold W
  exact_mod_cast he

def initial (width bw r : Word w) := scale r (scaleInput width bw)
def words (width : Word w) (b : ℕ) (x : Point w d) (den : Digits w) :=
  fun i => quotient width (scale (power width (word w b)) (x i)) den b

theorem initial_eq {R : ℕ} (h : Cap w u) (hB : B ≤ w) (hr : |(R:ℤ)| ≤ W u^5) :
    Rep u 6 (initial (word w w) (word w B) (word w R)) ((2^B*R:ℕ):ℤ) := by
  have he := (Rep.powB h hB).times hr
  rw [BitVec.ofInt_natCast,mul_comm (R:ℤ)] at he
  push_cast; exact he

theorem scan_scale {R : ℕ} {x : Point w d} {z : Tuple d} (hx : ∀ i, Rep u 2 (x i) (z i))
    (h : Cap w u) (hB : B ≤ w) (hr : |(R:ℤ)| ≤ W u^5) :
    Rep u 6 (scan (word w w) x (initial (word w w) (word w B) (word w R))) (scaleNum B R z) :=
  scan_eq h (by decide) (fun i => (hx i).grow (by decide)) (initial_eq h hB hr)

theorem pow_word (h : Cap w u) :
    power (word w w) (word w (32*u)) = BitVec.ofInt w (2^(32*u)) := by
  have := h.bits
  rw [power_eq (by omega),word,← BitVec.ofInt_natCast]; push_cast; rfl

theorem words_eq {x : Point w d} {z : Tuple d} (hx : ∀ i, Rep u 2 (x i) (z i))
    (h : Cap w u) {den : Digits w} {s : ℕ} (hd : Rep u 6 den s) (hs : 0 < s)
    (hm : maxAbs z ≤ s) (i : Fin d) :
    words (word w w) (32*u) x den i = BitVec.ofInt w (grid (32*u) z s i) := by
  rw [words,pow_word h]
  have he : |(2:ℤ)^(32*u)| ≤ W u^32 := by rw [abs_of_pos (by positivity),powW]
  exact ((hx i).times he).div hd h (by decide) (by decide) (by exact_mod_cast hs)
    (grid_valid _ z hs hm i)

end NormANN.Wide
