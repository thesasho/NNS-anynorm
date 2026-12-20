import NormANN.Source.Proof.Inspection

namespace NormANN.Source.Tests.Inspection
open RamLang Source.Inspection

private def rejected (spec : Source.Inspection.Image) := spec.inspect.toOption.isNone

private def replace (spec : Source.Inspection.Image) (pc : Nat) (op : WordRam.Instr 16) : Source.Inspection.Image :=
  {spec with image := {spec.image with code := spec.image.code.setIfInBounds pc op}}

private def mutations (spec : Source.Inspection.Image) : Bool := Id.run do
  let p := spec.source
  let code := spec.image.code
  let some call := code.findIdx? (fun i => match i with | .call .. => true | _ => false)
    | return false
  let some ret := code.findIdx? (fun i => match i with | .jumpReg .. => true | _ => false)
    | return false
  -- Redirect to a valid but different body. The image length stays fixed.
  let target := if code[call]? == some (.call ABI.link (p.entries 3 0))
    then p.entries 3 1 else p.entries 3 0
  let adapter := (Source.Adapter.core p).code.size
  let start := if spec.build then (Source.Adapter.beginCode true).length
    else (Source.Adapter.prepare p false).length
  return spec.inspect.toOption.isSome &&
    rejected {spec with bundle := {spec.bundle with functions := spec.bundle.functions.pop}} &&
    rejected {spec with space := spec.space-1} &&
    rejected {spec with image := {spec.image with ports := []}} &&
    rejected {spec with image := {spec.image with ports := [p.mark 3,code.size-1]}} &&
    rejected (replace spec call (.call ABI.link target)) &&
    rejected (replace spec (adapter+start+12) (.call ABI.link (p.entries 3 0))) &&
    rejected (replace spec ret (.jump 1)) &&
    rejected (replace spec (code.size-1) (.jump 0))

#guard mutations build
#guard mutations query

end NormANN.Source.Tests.Inspection
