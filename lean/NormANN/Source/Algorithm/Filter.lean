import NormANN.Source.Algorithm.Solver

namespace NormANN.Source.Algorithm

def filtering : Bundle := ram_module Filter after solver {
  fn classify(ctx, id, anchor, node, cut) {
    let size = 4 * load(ctx + 1);
    let point = size * id;
    let center = size * anchor;
    if (cut == 1) {
      return paint(ctx, point, center, node + 3);
    }
    return check(ctx, point, center, 3);
  }

  fn collect_ids(ctx, src, len, dst, anchor, node, cut, side) {
    let count = 0;
    while (len != 0) {
      let id = load(src);
      if (classify(ctx, id, anchor, node, cut) == side) {
        store(dst + count, id);
        count = count + 1;
      }
      src = src + 1;
      len = len - 1;
    }
    return count;
  }

  fn balanced(len, left, right) {
    let limit = 4095 * len;
    if (4096 * left <= limit) {
      if (4096 * right <= limit) {
        return 3;
      }
    }
    return 0;
  }

  fn choose(ctx, src, len, dst, anchor, node) {
    let left = collect_ids(ctx, src, len, dst, anchor, node, 0, 0);
    if (2 * left <= len) {
      store(node, left);
      store(node + 1, 0);
      return 2;
    }
    left = collect_ids(ctx, src, len, dst, anchor, node, 1, 0);
    let right = collect_ids(ctx, src, len, dst + left, anchor, node, 1, 1);
    store(node, left);
    store(node + 1, right);
    return balanced(len, left, right);
  }
}

end NormANN.Source.Algorithm
