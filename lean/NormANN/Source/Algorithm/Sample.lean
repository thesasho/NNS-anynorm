import NormANN.Source.Algorithm.Filter

namespace NormANN.Source.Algorithm

def sampling : Bundle := ram_module Sampling after filtering {
  fn copy_seed(dst, src, len) {
    let i = 0;
    while (i < len) {
      store(dst + i, random(src + i));
      i = i + 1;
    }
    return 0;
  }

  fn draw(ctx, src, len, dst, node, cursor, range) {
    let index = random(cursor) % range;
    if (index < len) {
      let anchor = load(src + index);
      copy_seed(node + 3, cursor + 1, load(ctx + 11));
      let tag = choose(ctx, src, len, dst, anchor, node);
      store(node + 2, anchor);
      return tag;
    }
    return 0;
  }

  fn sample_node(ctx, src, len, dst, node, cursor) {
    let range = power(load(ctx + 4), count_digits(len - 1, 1));
    let n = load(ctx + 10);
    let step = 1 + load(ctx + 11);
    while (n != 0) {
      let tag = draw(ctx, src, len, dst, node, cursor, range);
      if (tag != 0) {
        return tag;
      }
      cursor = cursor + step;
      n = n - 1;
    }
    return 0;
  }
}

end NormANN.Source.Algorithm
