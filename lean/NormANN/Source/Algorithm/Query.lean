import NormANN.Source.Algorithm.Path

namespace NormANN.Source.Algorithm

def query : Bundle := ram_module Query after path {
  fn lookup(ctx, point, root) {
    let count = load(ctx + 9);
    let span = load(ctx + 12);
    while (count != 0) {
      let hit = search(ctx, point, root);
      if (hit != 0) {
        return hit;
      }
      root = root + span;
      count = count - 1;
    }
    return 0;
  }

  fn query(ctx) {
    let point = retained_size(ctx);
    return lookup(ctx, point, 4 * load(ctx + 1) * load(ctx));
  }
}

end NormANN.Source.Algorithm
