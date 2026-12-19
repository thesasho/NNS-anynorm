import NormANN.Source.Algorithm.Arithmetic

namespace NormANN.Source.Algorithm

/-- Slots 14–18 hold the running scale and then the distance. Slots 19–23
    hold the anchor. All coordinate temporaries fit in slots 24–33. -/
def distance : Bundle := ram_module Distance after arithmetic {
  fn difference(tmp, x, y, i, width) {
    let offset = 4 * i;
    let other = tmp + 5;
    wide_input(tmp, x + offset, width);
    wide_input(other, y + offset, width);
    return wide_linear(tmp, tmp, 1, other, 0 - 1);
  }

  fn scan(den, tmp, x, y, d, width) {
    let i = 0;
    while (i < d) {
      difference(tmp, x, y, i, width);
      wide_abs(tmp, tmp, width);
      wide_max(den, den, tmp, width);
      i = i + 1;
    }
    return den;
  }

  fn fill_grid(buf, den, tmp, x, y, d, width, bits, factor) {
    let i = 0;
    while (i < d) {
      difference(tmp, x, y, i, width);
      wide_linear(tmp, tmp, factor, tmp, 0);
      store(buf + i, wide_div(tmp, den, bits, width));
      i = i + 1;
    }
    return buf;
  }

  fn measure(ctx, x, y) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let bits = 32 * load(ctx + 7);
    let factor = power(width, bits);
    let den = ctx + 14;
    let base = ctx + 19;
    let tmp = ctx + 24;
    wide_unit(den, load(ctx + 3), width);
    wide_linear(den, den, load(ctx + 13), den, 0);
    wide_linear(base, den, factor, den, 0);
    scan(den, tmp, x, y, d, width);
    let buf = fill_grid(ctx - d, den, tmp, x, y, d, width, bits, factor);
    let value = norm(buf) + d + 1;
    return wide_linear(den, den, value, den, 0);
  }

  fn check(ctx, x, y, multiplier) {
    let dist = measure(ctx, x, y);
    let base = ctx + 19;
    wide_linear(base, base, multiplier, base, 0);
    return wide_ge(base, dist, 1, load(ctx + 4));
  }

  fn normalize(ctx, x, y) {
    let dist = measure(ctx, x, y);
    return wide_max(dist, ctx + 19, dist, load(ctx + 4));
  }
}

end NormANN.Source.Algorithm
