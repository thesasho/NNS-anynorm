import NormANN.Source.Proof.Public

namespace NormANN.Source.Tests.Adapter
open WordRam RamLang Port Source.Adapter

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def fixture := ram_module Public after Algorithm.sizing {
  fn probe(ctx) {
    return load(ctx + 5);
  }
}

def program := Port.link fixture "probe"
def entry := fixture.functions[6]'(by decide)
theorem sizing : Sizing.Library program := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fit (s : Shape) (hs : s.Room) (build : Bool) :
    program.FitsAt 3 (image program build 5) s.w := by
  have h : 1024 < modulus s.w := by
    have := (Nat.lt_two_pow_self (n := s.w))
    have := s.bit_pos
    unfold Shape.Room at hs
    unfold modulus
    omega
  have size : (image program build 5).code.size ≤ 1024 := by cases build <;> decide
  have frames : (program.layout 3).all (fun l => decide (l.frameWords ≤ 1024)) := by decide
  exact ⟨size.trans_lt h,fun l hl => (of_decide_eq_true (List.all_eq_true.mp frames l hl)).trans_lt h⟩

theorem time (s : Shape) (build : Bool) : overhead s build+19 ≤ (limits s build).steps := by
  have big := s.scale.big
  have dim : 2^30 * (s.d*s.k) ≤ s.W := (base_le s.hd s.hk1).1
  have bound : 4096*(s.rounds*s.W) ≤ s.work := by
    unfold Shape.work
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_right _ (show 4096 ≤ s.W by omega)).trans
      ((sq s.W).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have h1 := Nat.le_mul_of_pos_left s.W s.round_pos
  have h2 := Nat.le_mul_of_pos_right s.rounds (by omega : 0 < s.W)
  have h3 : 4096*Nat.clog 2 s.n+1 ≤ s.rounds := Nat.le_mul_of_pos_left _ s.copy_pos
  apply le_trans _ (show s.work ≤ (limits s build).steps by
    cases build
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ s.hn)
  cases build <;> simp only [overhead,startup,if_true,Bool.false_eq_true,if_false,Sizing.work] <;> omega

/-- A single read inside the smallest possible reservation for this exact
    entry. Dirty memory outside the loaded words is unconstrained. -/
theorem probe (s : Shape) (hs : s.Room) (build : Bool)
    (oracle : Tuple s.d → ℤ) (ρ : RandomMemory s.w) (bits : Nat) (m : DataMemory s.w) :
    ∃ t, Runs (image program build 5) oracle ρ bits (protect s build) (limits s build)
      (s.start (protect s build) m) t ∧ t.regs 0 = word s.w s.keep ∧
      ∀ a, a.toNat < live s build → t.mem a = m a := by
  let c := context s build
  let e := env s build 5 hs oracle ρ bits
  let post : Post s.d s.w := fun flow out xs => flow = .returned (word s.w s.keep) ∧
    (∀ a, a.toNat < live s build → out a = m a) ∧
    xs = [.access (.dataRead (word s.w c+word s.w 5) (word s.w s.keep))]
  have high : c+stackOffset+5 ≤ (limits s build).words := by
    rw [words]
    exact capacity s build 5 (by decide)
  have wf : (limits s build).words < modulus s.w := by rw [words]; exact fits s build hs
  have prog := machine (post := post) (f := entry) (work := 19) (peak := 0)
    sizing hs oracle ρ bits m (fit s hs build) rfl (by decide) rfl (by decide) (by decide) (time s build)
  have ok : ∀ flow out xs, post flow out xs → (∃ v, flow = .returned v) ∧
      Safe e (protect s build) (limits s build) xs := by
    rintro _ _ _ ⟨rfl,_,rfl⟩
    have addr : (word s.w c+word s.w 5).toNat = c+5 := by
      rw [word_add,word_toNat_of_lt (by unfold stackOffset at high; omega)]
    refine ⟨⟨_,rfl⟩,?_⟩
    simp [Safe,accesses,Compiler.Separated,ABI.applicationEvent,Permitted,addr,e,env,stack,c,stackOffset]
    unfold stackOffset at high
    omega
  have body : ∀ mem, Prepared s build mem → (∀ a, a.toNat < live s build → mem a = m a) →
      Contract program e (5-entry.frameSize) entry.body [some (word s.w c),none,none] mem post 19 0 := by
    intro mem ready liveMem
    have value : mem (word s.w c + word s.w 5) = word s.w s.keep := by
      rw [word_add]
      cases build with
      | true => exact Sizing.Ready.kept ready
      | false => exact (show _ ∧ _ from ready).2
    apply Contract.ofEval
    · port_pure
      port_read value
      exact .ret rfl
    · exact ⟨rfl,liveMem,rfl⟩
    · exact le_rfl
    · exact le_rfl
  obtain ⟨t,out,xs,run,⟨value,unchanged,_⟩,app⟩ := prog body ok
  refine ⟨t,run,by injection value,?_⟩
  intro a ha
  have low : live s build ≤ context s build := by
    have := s.prefix_size
    cases build <;> simp [live,context,vectors]; omega
  exact (app _ (fun h => by
    have hbase : context s build+stackOffset ≤ a.toNat := h.1
    omega)).trans (unchanged a ha)

def replay (build : Bool) (space : Nat) : Bool :=
  let s : Shape := ⟨1,1,2,1,2048,by decide,by decide,by decide,by decide,by decide⟩
  let r := WordRam.run (image program build space).code (zeroMemory s.w) 5000
    (s.start (protect s build) (fun _ => word s.w 999))
  r.reason == .halted && (r.state.regs 0).toNat == s.keep &&
    (r.state.mem (word s.w (live s build-1))).toNat == 999

#guard replay true 5 && replay false 5
#guard !(replay true 4) && !(replay false 4)

end NormANN.Source.Tests.Adapter
