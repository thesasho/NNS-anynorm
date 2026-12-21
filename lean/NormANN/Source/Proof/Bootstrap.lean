import NormANN.Source.Proof.Pointers

namespace NormANN.Source.Adapter
open WordRam RamLang RamLang.Compiler Port Sizing

def beginCode (build : Bool) := locate build ++ capture false 6
def sizeCode (source : Port.Program) :=
  invoke source 5 14 65 ++ (relocate ++ capture true 14)
def prepare (source : Port.Program) (build : Bool) :=
  beginCode build ++ if build then sizeCode source else []

def startup (s : Shape) (build : Bool) := if build then 93+Sizing.work s else 15
def live (s : Shape) (build : Bool) := if build then s.inputWords else s.keep+4*s.d

def Prepared (s : Shape) (build : Bool) (mem : DataMemory s.w) : Prop :=
  let c := context s build
  if build then Ready s c mem
  else Inputs s (word s.w c) mem ∧ mem (word s.w (c+5)) = word s.w s.keep

variable {s : Shape} {build : Bool} {e : Port.Env s.d s.w} {p : NormANN.Program}
    {l : Limits} {r : Machine s.w} {source : Port.Program} {c c' : Nat}

theorem transport {m t : DataMemory s.w} (ready : Ready s c m)
    (h : ∀ i, i < 14 → t (word s.w (c'+i)) = m (word s.w (c+i))) : Ready s c' t := by
  refine ⟨⟨(h 0 (by decide)).trans ready.n,?_,?_,?_,?_⟩,?_⟩
  · rw [WordRam.word_add,h _ (by decide),← WordRam.word_add]; exact ready.d
  · rw [WordRam.word_add,h _ (by decide),← WordRam.word_add]; exact ready.k
  · rw [WordRam.word_add,h _ (by decide),← WordRam.word_add]; exact ready.B
  · rw [WordRam.word_add,h _ (by decide),← WordRam.word_add]; exact ready.width
  · intro j
    have hj : j.val < 9 := j.isLt
    rw [Nat.add_assoc,h _ (by omega),←Nat.add_assoc]
    exact ready.derived j

theorem begin_steps (hc : CodeAt p.code r.pc (beginCode build))
    (regs : r.regs = (s.start (protect s build) r.mem).regs)
    (bound : initialBase s build+6 ≤ l.words) (fit : l.words ≤ modulus s.w) :
    ∃ t, Walk p e (protect s build) l r t (beginCode build).length ∧
      t.pc = r.pc+(beginCode build).length ∧ t.regs 11 = word s.w (initialBase s build) ∧
      Inputs s (word s.w (initialBase s build)) t.mem ∧
      t.mem (word s.w (initialBase s build+5)) = word s.w (protect s build) ∧
      ∀ a, a.toNat < live s build → t.mem a = r.mem a := by
  obtain ⟨u,h,pc,mem,base,args⟩ := locate_steps (e := e) (l := l) (k := protect s build) hc.prefix regs
  have lo : protect s build ≤ initialBase s build := by
    cases build <;> simp [initialBase,protect,context,vectors]; omega
  obtain ⟨t,g,endpc,addr,values,out⟩ := capture_steps (e := e) (relocate := false) (src := 0)
    (n := 6) (s := u) (by rw [pc]; exact hc.suffix) base lo bound fit (by simp)
  have val (i : Nat) (hi : i < 6) :
      t.mem (word s.w (initialBase s build+i)) = (s.start (protect s build) r.mem).regs (inputReg i) := by
    rw [values i hi]
    exact (args i hi).trans (by rw [regs])
  unfold beginCode
  rw [List.length_append]
  refine ⟨t,h.trans g,by rw [endpc,pc,Nat.add_assoc],addr,
    ⟨val 0 (by decide),?_,?_,?_,?_⟩,val 5 (by decide),?_⟩
  · rw [WordRam.word_add]; exact val 1 (by decide)
  · rw [WordRam.word_add]; exact val 2 (by decide)
  · rw [WordRam.word_add]; exact val 3 (by decide)
  · rw [WordRam.word_add]; exact val 4 (by decide)
  · intro a ha
    have hl : live s build ≤ initialBase s build := by cases build <;> simp [live,initialBase,context,vectors]
    rw [out _ (.inl (by omega)),mem]

theorem size_steps (lib : Library source) (hs : s.Room)
    (linked : Linked source 3 1 p) (fit : source.FitsAt 3 p s.w)
    (hc : CodeAt p.code r.pc (sizeCode source)) (addr : r.regs 11 = word s.w s.inputWords)
    (input : Inputs s (word s.w s.inputWords) r.mem)
    (words : e.words = l.words) (hi : context s true + 14 ≤ l.words) :
    ∃ t n, Walk p e 0 l r t n ∧ n ≤ 79+Sizing.work s ∧
      t.pc = r.pc+(sizeCode source).length ∧ t.regs 11 = word s.w (context s true) ∧
      Ready s (context s true) t.mem ∧ ∀ a, a.toNat < s.inputWords → t.mem a = r.mem a := by
  let et := {e with stack := temp s}
  have gap : s.inputWords+14+65 ≤ context s true := temp_before s
  have wf : l.words ≤ modulus s.w := words ▸ e.fit
  have res : Reservation et 0 l s.inputWords 14 65 :=
    ⟨rfl,words,Nat.zero_le _,show s.inputWords+14+65 ≤ e.words by omega,
      show s.inputWords+14+65 < modulus s.w by omega⟩
  have ret : r.pc+13 < modulus s.w := hc.suffix.prefix.address_fits fit.1
  obtain ⟨u,n,out,xs,walk,time,_,upc,usp,⟨result,rfl,rfl⟩,app⟩ :=
    launch (id := 5) linked fit hc.prefix ret addr res lib.sizing
      (by rw [lib.id]; decide) rfl (show 57 ≤ 65 by decide)
      (Sizing.contract (free := 8) lib hs et input le_rfl) (by
        rintro _ _ _ ⟨rfl,rfl,rfl⟩
        exact ⟨⟨_,rfl⟩,Sizing.safe (Nat.zero_le _) (by omega) wf le_rfl⟩)
  have first : Walk p e 0 l r u n := by
    rw [requests_ordinary] at walk
    exact walk
  have ready : Ready s s.inputWords u.mem := by
    apply transport (initialized input (by omega))
    intro i ilt
    apply app
    change ¬ (s.inputWords+14 ≤ (word s.w (s.inputWords+i)).toNat ∧ _)
    rw [word_toNat_of_lt (by omega)]
    omega
  have relocateCode : CodeAt p.code u.pc (relocate ++ capture true 14) := by
    rw [upc]; exact hc.suffix
  obtain ⟨v,second,vpc,vmem,dst,src⟩ :=
    relocate_steps (e := e) (k := 0) (l := l) relocateCode.prefix usp
      (by injection result) ready.toInputs (by omega) wf
  obtain ⟨t,last,tpc,base,values,frame⟩ := capture_steps (e := e) (s := v) (relocate := true)
    (n := 14) (src := s.inputWords) (by rw [vpc]; exact relocateCode.suffix) dst
    (Nat.zero_le _) hi wf (fun _ => ⟨src,by omega⟩)
  refine ⟨t,n+8+56,(first.trans second).trans last,by omega,?_,base,?_,?_⟩
  · change t.pc = r.pc+77
    change t.pc = v.pc+56 at tpc
    omega
  · apply transport ready
    intro i ilt
    rw [values _ ilt,From,ite_eq_left rfl,vmem]
  · intro a ha
    rw [frame _ (.inl (by omega)),vmem,app a,writeFields_frame]
    · change s.inputWords+5+9 ≤ modulus s.w
      omega
    · exact .inl (by omega)
    · exact fun h => (Nat.not_le.mpr (show a.toNat < s.inputWords+14 by omega)) h.1


theorem prepare_steps (lib : Library source) (hs : s.Room)
    (linked : Linked source 3 1 p) (fit : source.FitsAt 3 p s.w)
    (hc : CodeAt p.code r.pc (prepare source build))
    (regs : r.regs = (s.start (protect s build) r.mem).regs)
    (words : e.words = l.words) (hi : context s build + 14 ≤ l.words) :
    ∃ t n, Walk p e (protect s build) l r t n ∧ n ≤ startup s build ∧
      t.pc = r.pc+(prepare source build).length ∧ t.regs 11 = word s.w (context s build) ∧
      Prepared s build t.mem ∧ ∀ a, a.toNat < live s build → t.mem a = r.mem a := by
  have bound : initialBase s build + 6 ≤ l.words := by
    cases build
    · change context s false + 6 ≤ l.words
      omega
    · have gap := temp_before s
      simp only [initialBase,ite_true,temp] at *
      omega
  obtain ⟨u,h,pc,base,inputs,kept,liveMem⟩ :=
    begin_steps (e := e) hc.prefix regs bound (words ▸ e.fit)
  cases build with
  | false =>
    exact ⟨u,15,h,le_rfl,pc,base,⟨inputs,kept⟩,liveMem⟩
  | true =>
    obtain ⟨t,n,g,time,endpc,addr,ready,frame⟩ := size_steps (r := u) (e := e) lib hs linked fit
      (by rw [pc]; exact hc.suffix) base inputs words hi
    refine ⟨t,14+n,h.trans g,?_,?_,addr,ready,fun a ha => (frame a ha).trans (liveMem a ha)⟩
    · change 14+n ≤ 93+Sizing.work s
      omega
    · rw [endpc,pc,Nat.add_assoc]
      rfl

end NormANN.Source.Adapter
