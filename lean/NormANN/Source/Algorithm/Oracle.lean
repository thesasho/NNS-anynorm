import NormANN.Source.Algorithm.Wide
import NormANN.Source.Compiler.External

namespace NormANN.Source.Algorithm

def oracle : Bundle := ram_extern Oracle after wide {
  fn norm(buffer);
}

end NormANN.Source.Algorithm
