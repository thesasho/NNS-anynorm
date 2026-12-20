import NormANN.Source.Proof.BuildForest
import NormANN.Source.Proof.World

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

theorem price_bound (s : Shape) : price s.d s.k ≤ s.W^24 := by
  have hb := s.scale.big
  have paint : Solver.work s.d (digits s.d s.k) ≤ s.W^21 :=
    (Solver.numerical_time s.hd s.hk1).2.2
  have recSize := s.scale.records
  unfold stride at recSize
  have h19 : 16*s.W^19 ≤ s.W^20 := s.scale.absorb
  have h20 : 16*s.W^20 ≤ s.W^21 := s.scale.absorb
  have h21 : 16*s.W^21 ≤ s.W^22 := s.scale.absorb
  have big := Nat.le_pow (a := s.W) (b := 21) (by decide)
  have he : drawWork s.d s.k 1+100 ≤ s.W^22 := by
    unfold drawWork copyWork chooseWork passWork classifyWork
    simp only [mul_one]; omega
  have cap := Nat.mul_le_mul he s.scale.cap
  rw [←pow_succ,show 22+1=23 by decide] at cap
  have h23 : 16*s.W^23 ≤ s.W^24 := s.scale.absorb
  have := Nat.le_pow (a := s.W) (b := 23) (by decide)
  unfold price nodeWork; omega

theorem tree_time (s : Shape) :
    treeWork s.n s.d s.k+46 ≤ s.n*height s.n*s.W^25 := by
  have hn := s.hn
  have hh : 1 ≤ height s.n := by unfold height; omega
  have hw := s.scale.big
  have hp := Nat.le_pow (a := s.W) (b := 24) (by decide)
  have hx := Nat.le_mul_of_pos_right s.n hh
  have hc : (3*height s.n+1)*s.n+1 ≤ 5*(s.n*height s.n) := by nlinarith
  have hg := Nat.mul_le_mul hc (price_bound s)
  have ha := Nat.mul_le_mul_left (s.n*height s.n) (s.scale.absorb (i := 24))
  have hb := Nat.mul_le_mul_left (s.n*height s.n) (show 65536 ≤ s.W^24 by omega)
  rw [mul_assoc] at hg
  rw [mul_comm 16,←mul_assoc,show 24+1=25 by decide] at ha
  unfold treeWork initWork growWork; omega

theorem build_time (s : Shape) :
    Adapter.overhead s true + work s.n s.d s.k ≤ s.n*s.work := by
  have hn := s.hn
  have hp : 0 < s.W := by have := s.scale.big; omega
  have ha := Nat.mul_le_mul_right (copies s.n s.k) (tree_time s)
  rw [show s.n*height s.n*s.W^25*copies s.n s.k = s.n*s.rounds*s.W^25 by
    unfold Shape.rounds; ring] at ha
  have start := (Adapter.startup_bound s).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 4 ≤ 25)))
  have sb := start.trans (Nat.le_mul_of_pos_left _ hn)
  rw [←mul_assoc] at sb
  have hb := Nat.mul_le_mul_left (s.n*s.rounds) (s.scale.absorb (i := 25))
  rw [mul_comm 16,←mul_assoc,show 25+1=26 by decide] at hb
  unfold Shape.work
  rw [←mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 26 ≤ 128)))
  change 1+(93+Sizing.work s)+15+2+((treeWork s.n s.d s.k+46)*copies s.n s.k+60) ≤ _
  omega

end NormANN.Source.Build
