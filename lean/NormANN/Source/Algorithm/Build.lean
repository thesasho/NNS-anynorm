import NormANN.Source.Algorithm.Tree

namespace NormANN.Source.Algorithm

def builder : Bundle := ram_module Build after tree {
  fn init_ids(dst, n) {
    let i = 0;
    while (i < n) {
      store(dst + i, i);
      i = i + 1;
    }
    return 0;
  }

  fn build_tree(ctx, ids, i) {
    let n = load(ctx);
    let root = 4 * load(ctx + 1) * n + load(ctx + 12) * i;
    let block = load(ctx + 10) * (1 + load(ctx + 11));
    let cursor = load(ctx + 8) * block * i;
    init_ids(ids, n);
    enqueue(root, ids, ids + n, n, cursor, 0);
    return grow(ctx, root);
  }

  fn build(ctx) {
    let ids = load(ctx + 5);
    let copies = load(ctx + 9);
    let i = 0;
    while (i < copies) {
      build_tree(ctx, ids, i);
      i = i + 1;
    }
    return ids;
  }
}

end NormANN.Source.Algorithm
