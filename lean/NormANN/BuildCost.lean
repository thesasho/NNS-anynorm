import NormANN.BuildForest
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

def buildTime (s : Shape) := duration (copies s.n s.k) (treeTime s.n s.d s.k) + 1

theorem price_bound (s : Shape) : price s.d s.k ≤ s.W^23 := by
  have hb := s.scale.big
  have hw : 0 < s.W := by omega
  have hpaint : paintTime s.d (digits s.d s.k) ≤ s.W^20 := (numerical_time s.hd s.hk1).2.2
  have hrec := s.scale.records
  unfold stride at hrec
  have h19 := Nat.pow_le_pow_right hw (by decide : 19 ≤ 20)
  have h20 := Nat.le_pow (a := s.W) (b := 20) (by decide)
  have he : 1+(drawTime s.d s.k 1+2) ≤ s.W^21 := by
    have h : 16*s.W^20 ≤ s.W^21 := s.scale.absorb
    unfold drawTime selectTime duration decisionTime passTime scatterTime judgeTime
    simp only [one_mul]; omega
  have hcap := Nat.mul_le_mul s.scale.cap he
  rw [← pow_succ',show 21+1=22 by decide] at hcap
  have h22 := Nat.le_pow (a := s.W) (b := 22) (by decide)
  have h23 : 16*s.W^22 ≤ s.W^23 := s.scale.absorb
  unfold price nodeTime; omega

theorem tree_time (s : Shape) :
    1+(treeTime s.n s.d s.k+1) ≤ s.n*height s.n*s.W^24 := by
  have hn := s.hn
  have hh : 1 ≤ height s.n := by unfold height; omega
  have hw := s.scale.big
  have hp := Nat.le_pow (a := s.W) (b := 23) (by decide)
  have hx := Nat.le_mul_of_pos_right s.n hh
  have hc : (3*height s.n+1)*s.n+1 ≤ 5*(s.n*height s.n) := by nlinarith
  have hg := Nat.mul_le_mul hc (price_bound s)
  have ha := Nat.mul_le_mul_left (s.n*height s.n) (s.scale.absorb (i := 23))
  have hb := Nat.mul_le_mul_left (s.n*height s.n) (show 32 ≤ s.W^23 by omega)
  rw [mul_assoc] at hg
  rw [mul_comm 16,← mul_assoc,show 23+1=24 by decide] at ha
  unfold treeTime duration growTime; omega

theorem build_time (s : Shape) : bootTime s+buildTime s*tickCost+3 ≤ s.n*s.work := by
  apply launch_cost s s.n s.hn
  have hp : 0 < s.W := by have := s.scale.big; omega
  have ha := Nat.mul_le_mul_left (copies s.n s.k) (tree_time s)
  rw [← mul_assoc,← mul_assoc,mul_comm (copies _ _) s.n,mul_assoc s.n] at ha
  change _ ≤ s.n*s.rounds*s.W^24 at ha
  have hb := Nat.mul_le_mul_left (s.n*s.rounds) (s.scale.absorb (i := 24))
  rw [mul_comm 16,← mul_assoc,show 24+1=25 by decide] at hb
  have hc : 0 < s.n*s.rounds*s.W^24 := Nat.mul_pos (Nat.mul_pos s.hn s.round_pos) (pow_pos hp _)
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 25 ≤ 124)))
  unfold buildTime duration; omega

end NormANN.Asm
