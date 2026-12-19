import NormANN.Source.Compiler.Modules

namespace NormANN.Source

/-- The three disjoint parts of the handwritten algorithm. -/
structure Report where
  common : List Listing
  buildOnly : List Listing
  queryOnly : List Listing

namespace Report

private def privatePart (base image : Bundle) : Except String (List Listing) := do
  let n := base.functions.size
  unless image.functions.toList.take n == base.functions.toList &&
      image.listings.toList.take n == base.listings.toList do
    throw "the image does not extend the designated shared prefix"
  unless image.functions.map (·.name) == image.listings.map (·.name) do
    throw "function names and source listings disagree"
  return image.listings.toList.drop n

def collect (shared build query : Bundle) : Except String Report := do
  return ⟨shared.listings.toList, ← privatePart shared build, ← privatePart shared query⟩

def size (xs : List Listing) : Nat := (xs.map (·.lines.length)).sum

def totals (r : Report) : Nat × Nat × Nat :=
  let common := size r.common
  let b := size r.buildOnly
  let q := size r.queryOnly
  (common + b, common + q, common + b + q)

private def display (title : String) (rows : List Listing) (showSource : Bool) : IO Unit := do
  IO.println s!"{title} ({size rows} lines)"
  for group in (rows.map (·.group)).eraseDups do
    let fs := rows.filter (·.group == group)
    IO.println s!"  {group} ({size fs} lines)"
    for f in fs do
      IO.println s!"    {f.name}  {f.lines.length} lines, starting at line {f.firstLine}"
      if showSource then IO.println ("  " ++ f.text)

def print (r : Report) (showSource : Bool) : IO Unit := do
  display "Shared" r.common showSource
  display "Build only" r.buildOnly showSource
  display "Query only" r.queryOnly showSource
  let (b,q,total) := r.totals
  IO.println s!"Build {b}   Query {q}   Combined {total} lines"

end Report
end NormANN.Source
