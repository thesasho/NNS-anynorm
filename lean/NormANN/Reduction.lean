import NormANN.Width
namespace NormANN
open WordRam
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

def oracleBits (d k : ℕ) := 32*digits d k

namespace Shape
variable (s : Shape)
def setup (a : Tuple s.d → ℤ) : Setup s.d := ⟨s.k,s.B,a⟩
def image (a : Tuple s.d → ℤ) (h : s.Room) (ρ : RandomMemory s.w) :=
  ((s.setup a).forestCodec (s.room_facts h).1 (s.room_facts h).2.1).get ρ 0

def Legal (P : Fin s.n → Tuple s.d) := ∀ i, InBox (2*s.B) (P i)
def Loaded (mem : DataMemory s.w) (P : Fin s.n → Tuple s.d) :=
  ∀ i, containsPoint mem (4*s.d*i.val) (P i)

def BuildSpec (bp : Program) :=
  ∀ (hw : s.Room) (a : Tuple s.d → ℤ) (N : John s.d), Accurate N (oracleBits s.d s.k) a →
  ∀ P, s.Legal P → ∀ mem, s.Loaded mem P → ∀ ρ, ∃ idx,
    Runs bp a ρ (oracleBits s.d s.k) 0 s.budget.build (s.start 0 mem) idx ∧
    idx.regs 0 = word s.w s.keep ∧
    (s.setup a).Stored (s.room_facts hw).1 idx.mem P ((s.setup a).build P (s.image a hw ρ))

def QuerySpec (qp : Program) :=
  ∀ (hw : s.Room) (a : Tuple s.d → ℤ) (N : John s.d), Accurate N (oracleBits s.d s.k) a →
  ∀ P, s.Legal P → ∀ mem u,
    (s.setup a).Stored (s.room_facts hw).1 mem P ((s.setup a).build P u) →
  ∀ q : Tuple s.d, InBox (2*s.B) q → containsPoint mem s.keep q →
  ∀ ρ, ∃ out,
    Runs qp a ρ (oracleBits s.d s.k) s.keep s.budget.query (s.start s.keep mem) out ∧
    out.regs 0 = word s.w (((s.setup a).lookup s.n (s.room_facts hw).1 mem).elim 0 fun i => i.val+1)

theorem assemble {bp qp : Program} (hw : s.Room) (pb : bp.code.size ≤ s.w) (pq : qp.code.size ≤ s.w)
    (hb : s.BuildSpec bp) (hq : s.QuerySpec qp)
    (N : John s.d) (a : Tuple s.d → ℤ) (ha : Accurate N (oracleBits s.d s.k) a)
    (P : Fin s.n → Tuple s.d) (hp : s.Legal P) :
    s.Implements bp qp (oracleBits s.d s.k) s.budget N a P := by
  obtain ⟨hc,hl,h3,hr,_,ht⟩ := s.room_facts hw
  have valid : (s.setup a).Valid N := ⟨s.hd,s.hk1,ha⟩
  have hfit := s.fits hw bp qp pb pq
  have hns : s.n < 2^s.w := hfit.2.2.1
  obtain ⟨hs,hp'⟩ := valid.answers_ram hc hl hr P
  refine ⟨hfit,?_⟩
  intro mem data
  refine ⟨(s.setup a).answer hc hl P,?_,fun ρ q _ => hs ρ q,fun q _ => hp' q⟩
  intro ρ
  obtain ⟨idx,run,kept,st⟩ := hb hw a N ha P hp mem data ρ
  refine ⟨idx,run,kept,?_⟩
  intro q box out moved loaded ρ'
  have size := (s.setup a).build_fits hc P s.hn (s.image a hw ρ)
  obtain ⟨r,step,val⟩ := hq hw a N ha P hp out _ (st.frame moved size) q box loaded ρ'
  have he := Setup.lookup_correct (s.image a hw ρ) st moved s.hn hns h3 ht s.bw hp box loaded
  rw [he] at val
  exact ⟨r,step,val⟩

end Shape

theorem reduction (bp qp : Program) (hb : ∀ s : Shape, s.BuildSpec bp)
    (hq : ∀ s : Shape, s.QuerySpec qp) : Target := by
  let C := 2^55 + bp.code.size + qp.code.size
  have hc : 2^55 ≤ C := by unfold C; omega
  refine ⟨bp,qp,oracleBits,Shape.budget,C,by omega,?_⟩
  intro s ε he he' hk hw
  have h : s.Room := s.sufficient hc hw
  have hsize := (Nat.le_mul_of_pos_right C s.bit_pos).trans hw
  have pb : bp.code.size ≤ s.w := by unfold C at hsize; omega
  have pq : qp.code.size ≤ s.w := by unfold C at hsize; omega
  exact ⟨s.precision.1, s.precision.2.trans
    (Nat.mul_le_mul_right _ ((by decide : 992 ≤ 2^55).trans hc)),
    s.bounds he he' hk hc,s.assemble h pb pq (hb s) (hq s)⟩

end
end NormANN
