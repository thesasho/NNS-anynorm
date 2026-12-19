import NormANN.Source.Algorithm.Oracle

namespace NormANN.Source.Algorithm

/-- Context slots 0 through 4 hold n, d, k, B and the word width.
    Slot 5 becomes the retained length. Slots 6 through 13 hold the
    derived parameters in the order used by the numerical routines. -/
def sizing : Bundle := ram_module Sizing after oracle {
  fn count_digits(x, shift) {
    let count = 0;
    while (x != 0) {
      x = x >> shift;
      count = count + 1;
    }
    return count;
  }

  fn quotient(x, k) {
    let q = 0;
    while (k <= x) {
      x = x - k;
      q = q + 1;
    }
    return q;
  }

  fn power(width, exponent) {
    return ((0 - 1) >> (width - exponent)) + 1;
  }

  fn retained_size(ctx) {
    let n = load(ctx);
    let d = load(ctx + 1);
    let k = load(ctx + 2);
    let width = load(ctx + 4);

    let levels = count_digits(4 * d - 1, 2) + 1;
    let digits = 30 + count_digits(d * k - 1, 1);
    let depth = count_digits(n - 1, 1);
    let height = 4096 * depth + 1;
    let copies = power(width, quotient(depth + k - 1, k)) * 7;
    let cap = 4096 * (14 + count_digits(k, 1));

    let iterations = power(width, 14 * digits);
    let sample = levels * (iterations * (20 * digits * d)) + levels * d;
    let tree = (3 + sample) * (4 * n);
    let kept = 4 * d * n + tree * copies;
    let radius = 70368744177664 * levels * (k * k);

    store(ctx + 5, kept);
    store(ctx + 6, levels);
    store(ctx + 7, digits);
    store(ctx + 8, height);
    store(ctx + 9, copies);
    store(ctx + 10, cap);
    store(ctx + 11, sample);
    store(ctx + 12, tree);
    store(ctx + 13, radius);
    return kept;
  }
}

end NormANN.Source.Algorithm
