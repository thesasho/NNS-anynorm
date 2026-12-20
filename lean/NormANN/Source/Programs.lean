import NormANN.Source.Algorithm.Build
import NormANN.Source.Algorithm.Query
import NormANN.Source.Compiler.Report

namespace NormANN.Source

/-- Both images start with the common numerical library. Their private
    modules end at the two public entry functions. -/
def sharedSource := Algorithm.solver
def buildSource := Algorithm.builder
def querySource := Algorithm.query

def sourceReport (showSource : Bool) : IO Unit := do
  let r ← IO.ofExcept (Report.collect sharedSource buildSource querySource)
  r.print showSource

end NormANN.Source
