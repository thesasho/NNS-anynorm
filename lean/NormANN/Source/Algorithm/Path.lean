import NormANN.Source.Algorithm.Solver

namespace NormANN.Source.Algorithm

/-- Tags 0, 1, 2 and 3 denote failure, singleton, center and cut. -/
def path : Bundle := ram_module Path after solver {
  fn search(ctx, query, node) {
    let size = 4 * load(ctx + 1);
    let stride = 3 + load(ctx + 11);
    while (1 == 1) {
      let tag = load(node);
      if (tag == 0) {
        return 0;
      }
      let id = load(node + 1);
      let point = size * id;
      if (tag == 3) {
        if (paint(ctx, query, point, node + 3) == 1) {
          node = load(node + 2);
        } else {
          node = node + stride;
        }
      } else {
        if (check(ctx, query, point, 5) == 1) {
          return id + 1;
        }
        if (tag == 1) {
          return 0;
        }
        node = node + stride;
      }
    }
    return 0;
  }
}

end NormANN.Source.Algorithm
