import NormANN.Source.Algorithm.Tree
import NormANN.Source.Algorithm.Query
import NormANN.Source.Compiler.Report

namespace NormANN.Source

/-- Both images start with the common numerical library. Append private
    modules here as the two entry points are migrated. -/
def sharedSource := Algorithm.solver
def buildSource := Algorithm.tree
def querySource := Algorithm.query

def sourceReport (showSource : Bool) : IO Unit := do
  let r ← IO.ofExcept (Report.collect sharedSource buildSource querySource)
  r.print showSource

end NormANN.Source
