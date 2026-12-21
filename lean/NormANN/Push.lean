import NormANN.Zone
import NormANN.Placed

namespace NormANN.Asm
open WordRam

def ruleTag {S : Setup d} : S.Rule n → ℕ
  | .center _ => 2
  | .cut _ _ => 3
def ruleId {S : Setup d} : S.Rule n → Fin n
  | .center z | .cut z _ => z
def SeedIn (m : ℕ → Word w) (S : Setup d) (a : ℕ) : S.Rule n → Prop
  | .center _ => True
  | .cut _ ω => ∃ hw, (S.sampleCodec hw).read m (a+3) = ω

structure Forked (m : ℕ → Word w) (S : Setup d) (r : S.Rule n) (a right : ℕ) : Prop where
  tag : m a = word w (ruleTag r)
  id : m (a+1) = word w (ruleId r).val
  ptr : m (a+2) = word w right
  seed : SeedIn m S a r

variable {m t : ℕ → Word w} {S : Setup d} {r : S.Rule n}

theorem SeedIn.frame (h : SeedIn m S a r)
    (g : ∀ i, a+3 ≤ i → i < a+stride d S.k → t i = m i) :
    SeedIn t S a r := by
  cases r with
  | center => trivial
  | cut z ω =>
    obtain ⟨hw,he⟩ := h
    exact ⟨hw,(read_frame _ (fun i hi hj => g i hi (by unfold stride; omega))).trans he⟩

theorem Forked.frame {right : ℕ} (h : Forked m S r a right)
    (g : ∀ i, a ≤ i → i < a+stride d S.k → t i = m i) :
    Forked t S r a right := by
  have hs : 3 ≤ stride d S.k := Nat.le_add_right _ _
  exact ⟨(g _ le_rfl (by omega)).trans h.tag,(g _ (by omega) (by omega)).trans h.id,
    (g _ (by omega) (by omega)).trans h.ptr,h.seed.frame (fun i hi => g i (by omega))⟩

end NormANN.Asm
