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

end Shape
end

end NormANN
