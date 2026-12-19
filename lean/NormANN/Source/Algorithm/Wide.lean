import NormANN.Source.Compiler.Modules

namespace NormANN.Source.Algorithm

def wide : Bundle := ram_module Wide {
  fn carry(x, y, width) {
    let k = width >> 1;
    let bias = ((0 - 1) >> 1) + 1;
    return ((x + bias) >> k) - (bias >> k) + y;
  }
}

end NormANN.Source.Algorithm
