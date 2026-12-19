import NormANN.Source.Algorithm.Distance

namespace NormANN.Source.Algorithm

def objective : Bundle := ram_module Objective after distance {
  fn nonnegative(width, value) {
    if (value < power(width, width - 1)) {
      return 1;
    }
    return 0;
  }

  fn signed_shift(width, value, count) {
    if (nonnegative(width, value) == 1) {
      return value >> count;
    }
    return 0 - ((0 - value - 1) >> count) - 1;
  }

  fn sample_at(iter, draw, i, width, u, axis, delta) {
    let j = load(draw + i) % power(width, 10 * u);
    let v = load(iter + i) * power(width, 4 * u) + 16 * (j + 1);
    if (i == axis) {
      v = v + delta;
    }
    return v;
  }

  fn objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale) {
    difference(tmp, x, y, i, width);
    wide_linear(tmp, tmp, power(width, 32 * u), tmp, 0);
    let weight = v * power(width, level);
    wide_linear(tmp, tmp, scale, den, 0 - weight);
    wide_linear(tmp, tmp, power(width, 31 * u), tmp, 0);
    return wide_div(tmp, divisor, 32 * u, width);
  }

  fn objective_reply(width, u, value, squares) {
    let r = 512 * power(width, 7 * u) * value + squares + 16 * power(width, 12 * u);
    return signed_shift(width, r, 12 * u + 5);
  }

  -- Reuse the same denominator and the current iterate throughout the stencil.
  fn evaluate_at(ctx, x, y, level, draw, axis, delta) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let u = load(ctx + 7);
    let den = ctx + 14;
    let divisor = ctx + 19;
    let tmp = ctx + 24;
    let iter = ctx - 4 * d;
    let buf = ctx - d;
    let scale = 16 * power(width, 19 * u);
    wide_linear(divisor, den, scale, den, 0);
    let sum = 0;
    let i = 0;
    while (i < d) {
      let v = sample_at(iter, draw, i, width, u, axis, delta);
      sum = sum + v * v;
      store(buf + i, objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale));
      i = i + 1;
    }
    return objective_reply(width, u, norm(buf), sum);
  }

  fn attempt(ctx, x, y, level, draw) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let slopes = ctx - 2 * d;
    let center = evaluate_at(ctx, x, y, level, draw, d, 0);
    let ok = 1;
    let i = 0;
    while (i < d) {
      let right = evaluate_at(ctx, x, y, level, draw, i, 16);
      let left = evaluate_at(ctx, x, y, level, draw, i, 0 - 16);
      let slope = right - center;
      store(slopes + i, slope);
      ok = ok * nonnegative(width, 12 - (slope - (center - left)));
      i = i + 1;
    }
    return ok;
  }
}

end NormANN.Source.Algorithm
