import NormANN.Marks
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def tapeAddr (d u a i : ℕ) := a+scaleSpan d u*i
def thresholdAddr (d u a i : ℕ) := a+levels d*scaleSpan d u+d*i

structure Seeded (m : Store w) (S : Setup d) (b : ℕ) (ω : S.Coins) : Prop where
  image : ∃ a, m.loc 62 = word w a ∧ a+sampleWords d S.k ≤ b ∧
    ∃ hw, (S.sampleCodec hw).read m.data a = ω

theorem sample_size (d k : ℕ) :
    sampleWords d k = levels d * scaleSpan d (digits d k) + d*levels d := by
  unfold sampleWords scaleSpan rounds chunk base
  ring

variable {c : Context d w} {m t : Store w} {S : Setup d} {N : John d}
  {x z : Tuple d} {ω : S.Coins}

theorem Seeded.frame (h : Seeded m S b ω) (hg : Front m t n q) (hn : 63 ≤ n) (hb : b ≤ q) :
    Seeded t S b ω := by
  obtain ⟨a,hp,ha,hw,he⟩ := h.image
  refine ⟨a,(hg.loc 62 (by change 62 < n; omega)).trans hp,ha,hw,?_⟩
  have hd : (fun i : Fin (sampleWords d S.k) => t.data (a+i.val)) =
      (fun i => m.data (a+i.val)) := funext fun i => hg.data _ (by omega)
  unfold Codec.read at he ⊢
  rw [hd]; exact he

def spanExp := (var 1 * (20*var 7)) * fac 14
def selectTape := (assign 80 (var 62 + spanExp * var 70)).seq
  (assign 77 (var 62 + var 6 * spanExp + var 1 * var 70))

theorem select_run (r : Ready c m (digits d S.k) (b+3*d)) (hc : Cap w (digits d S.k))
    (h : Seeded m S b ω) (hl : m.loc 6 = word w (levels d))
    (i : Fin (levels d)) (hi : m.loc 70 = word w i.val) :
    let u := digits d S.k
    ∃ t, Run c selectTape m t 2 ∧ Keep m t 77 ∧
      (∃ a, t.loc 80 = word w a ∧ a+scaleSpan d u ≤ b ∧ TapeAt (u := u) t a (ω.1 i)) ∧
      (∃ a, t.loc 77 = word w a ∧ a+d ≤ b ∧ ThresholdAt (u := u) t a (fun j => ω.2 (i,j))) := by
  let u := digits d S.k
  obtain ⟨a,hp,ha,hw,he⟩ := h.image
  have hspan (t : Store w) (hk : Keep m t 77) : spanExp.eval t = word w (scaleSpan d u) := by
    have g := r.frame (hk.front b) (by decide)
    rw [spanExp,mul_eval,mul_eval,var_eval,g.dim,mul_eval,var_eval,g.scale,nat_eval,g.fac,
      (cap_power hc (by decide : 14 ≤ 32)).1,word_mul,word_mul,word_mul]; rfl
  let p := tapeAddr d u a i.val
  let q := thresholdAddr d u a i.val
  let s := m.set 80 (word w p)
  let t := s.set 77 (word w q)
  have hk : Keep m s 77 := Keep.set m 80 _ (by decide)
  have ht : Keep m t 77 := hk.save 77 _ (by decide)
  have h1 := Run.set c m 80 (var 62+spanExp*var 70) (word w p) (by decide) (by
    rw [add_eval,var_eval,hp,mul_eval,hspan m (.refl ..),var_eval,hi,word_mul,word_add]; rfl)
  have h2 := Run.set c s 77 (var 62 + var 6 * spanExp + var 1 * var 70) (word w q) (by decide) (by
    rw [add_eval,add_eval,var_eval,hk.loc _ (by decide),hp,mul_eval,var_eval,hk.loc _ (by decide),hl,
      hspan s hk,mul_eval,var_eval,hk.loc _ (by decide),r.dim,var_eval,hk.loc _ (by decide),hi,
      word_mul,word_mul,word_add,word_add]; rfl)
  have eq := S.sample_read hw m.data a
  dsimp only at eq
  rw [he] at eq
  rw [sample_size] at ha
  have hb : a+levels d*scaleSpan d u+d*levels d ≤ b := by rw [add_assoc]; exact ha
  have run := h1.seq h2
  refine ⟨_,run,ht,⟨p,(Store.other s 77 80 _ (by decide)).trans (Store.here ..),?_,?_⟩,
    q,Store.here ..,?_,?_⟩
  · have hle := Nat.mul_le_mul_left (scaleSpan d u) i.isLt
    rw [Nat.mul_succ,mul_comm _ (levels d)] at hle
    change p+scaleSpan d u ≤ b; unfold p tapeAddr; omega
  · intro l j k
    rw [ht.data,(eq.1 i l j k)]
    have hs : scaleSpan d u = (chosen d S.k).T*((chosen d S.k).retries*d) := by
      rw [scaleSpan,chunk,mul_comm d,mul_comm]; rfl
    have hh : chunk d u = (chosen d S.k).retries*d := by rw [chunk,mul_comm]; rfl
    unfold p tapeAddr; rw [hs,hh]; rfl
  · have hle := Nat.mul_le_mul_left d i.isLt
    rw [Nat.mul_succ] at hle; unfold q thresholdAddr; omega
  · intro k
    rw [ht.data,(eq.2 (i,k))]
    have hs : scaleSpan d u = (chosen d S.k).T*((chosen d S.k).retries*d) := by
      rw [scaleSpan,chunk,mul_comm d,mul_comm]; rfl
    unfold q thresholdAddr
    rw [hs,add_assoc (a+_),add_comm (d*i.val)]; rfl

end NormANN.Asm
