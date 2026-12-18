import NormANN.Approximation
namespace NormANN.Shape
set_option exponentiation.threshold 5000
variable (s : Shape)
def widthBase := 2*s.n*s.d*s.k
def bits := Nat.clog 2 s.widthBase

theorem base_facts :
    2*s.n ≤ s.widthBase ∧ 2*s.d*s.k ≤ s.widthBase ∧ s.d ≤ s.widthBase ∧ s.k ≤ s.widthBase := by
  have h1 := Nat.le_mul_of_pos_right (2*s.n) s.hd
  have h2 := Nat.le_mul_of_pos_right (2*s.n*s.d) s.hk1
  have h3 := Nat.mul_le_mul_right s.k (Nat.mul_le_mul_right s.d
    (Nat.le_mul_of_pos_right 2 s.hn))
  have h4 := Nat.le_mul_of_pos_right (2*s.d) s.hk1
  have h5 := Nat.le_mul_of_pos_left s.k (Nat.mul_pos (by decide : 0 < 2) s.hd)
  unfold widthBase; omega

theorem double : 2 ≤ s.widthBase := by have := s.base_facts; have := s.hn; omega
theorem bit_pos : 0 < s.bits := Nat.clog_pos (by decide) s.double

theorem envelope : s.n*s.work ≤ s.widthBase^4099 := by
  obtain ⟨hn,hd,_,_⟩ := s.base_facts
  have hk := s.hk1
  have hu : repeatUnits s.n s.k ≤ 2*s.n := by
    apply (Nat.pow_le_pow_iff_left (by omega : s.k ≠ 0)).mp
    rw [mul_pow]
    exact (units_upper s.hn hk).trans (Nat.mul_le_mul_left _ (Nat.le_pow hk))
  have hh : s.W^129 ≤ s.widthBase^4096 :=
    (s.local_bound (by decide)).trans (Nat.pow_le_pow_left hd _)
  calc
    _ ≤ s.n * ((repeatUnits s.n s.k)^2 * s.W^129) := by
        apply Nat.mul_le_mul_left
        unfold work
        exact (Nat.mul_le_mul_right _ s.rounds_bound).trans (by rw [mul_assoc,← pow_succ'])
    _ ≤ s.widthBase * (s.widthBase^2 * s.widthBase^4096) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.pow_le_pow_left (hu.trans hn) _) hh)
    _ = _ := by rw [← pow_add,← pow_succ']

def Room := 16384*s.bits ≤ s.w

theorem sufficient {C : ℕ} (hc : 2^55 ≤ C) (hw : C*s.bits ≤ s.w) : s.Room :=
  (Nat.mul_le_mul_right _ (le_trans (by decide) hc)).trans hw

theorem addresses (h : s.Room) : s.widthBase^4099 < 2^s.w := by
  refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) s.widthBase) _).trans_lt ?_
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  change s.bits*4099 < _
  have := s.bit_pos
  unfold Room at h; omega

theorem fits (h : s.Room) (bp qp : Program)
    (pb : bp.code.size ≤ s.w) (pq : qp.code.size ≤ s.w) :
    s.Fits s.budget bp qp := by
  have ha := s.addresses h
  have hb := s.envelope.trans_lt ha
  have hl := (Nat.le_pow (a := s.widthBase) (show 0 < 4099 by decide)).trans_lt ha
  have hn : s.n < 2^s.w := by have := s.base_facts.1; omega
  have hd := s.base_facts.2.2.1.trans_lt hl
  have hk := s.base_facts.2.2.2.trans_lt hl
  refine ⟨pb.trans_lt Nat.lt_two_pow_self,pq.trans_lt Nat.lt_two_pow_self,hn,hd,hk,?_,?_,
    (s.space_bound true).trans_lt hb,(s.rand_bound.trans hb.le),?_,(s.space_bound false).trans_lt hb,rfl⟩
  · exact s.prefix_size.trans (show s.keep ≤ s.space true by unfold space; omega)
  · change s.keep ≤ s.space true; unfold space; omega
  · change s.keep+4*s.d ≤ s.space false; simp [space,add_assoc]

theorem precision : 1 ≤ (chosen s.d s.k).b ∧
    (chosen s.d s.k).b ≤ 992*Nat.clog 2 (2*s.d*s.k) := by
  exact ⟨by change 1 ≤ 32*digits s.d s.k; unfold digits; omega,digits_le s.hd s.hk1⟩

theorem room_facts (h : s.Room) :
    10*digits s.d s.k ≤ s.w ∧ Nat.clog 2 s.n ≤ s.w ∧ 3 < 2^s.w ∧
    randomWords s.n s.d s.k < 2^s.w ∧ s.keep < 2^s.w ∧ treeWords s.n s.d s.k < 2^s.w := by
  have hu := s.envelope.trans_lt (s.addresses h)
  have ht : s.keep < 2^s.w := lt_of_le_of_lt
    (show s.keep ≤ s.space true by unfold space; omega) ((s.space_bound true).trans_lt hu)
  have hd := (digits_le s.hd s.hk1).trans
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 s.base_facts.2.1))
  have hn := Nat.clog_mono_right 2 (show s.n ≤ s.widthBase by have := s.base_facts.1; omega)
  refine ⟨?_,?_,?_,s.rand_bound.trans_lt hu,ht,s.tree_bound.trans_lt ht⟩ <;>
    have hp := s.bit_pos <;> unfold Room bits at * <;>
    have := Nat.lt_two_pow_self (n := s.w) <;> omega

end NormANN.Shape
