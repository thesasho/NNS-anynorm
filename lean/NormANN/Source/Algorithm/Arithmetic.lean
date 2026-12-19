import NormANN.Source.Algorithm.Sizing

namespace NormANN.Source.Algorithm

/-- Each wide pointer refers to five consecutive words. Linear combinations
    include copies, negation and subtraction. An output may equal an input
    pointer or be disjoint from its slice. -/
def arithmetic : Bundle := ram_module Arithmetic after sizing {
  fn wide_linear(out, x, a, y, b) {
    let i = 0;
    while (i < 5) {
      store(out + i, a * load(x + i) + b * load(y + i));
      i = i + 1;
    }
    return out;
  }

  fn wide_split(out, a, b, c, width) {
    let half = width >> 1;
    let radix = power(width, half);
    let extra = power(width, width % 2);
    store(out, a % radix);
    store(out + 1, a >> half);
    store(out + 2, extra * (b % radix));
    store(out + 3, extra * (b >> half));
    store(out + 4, extra * extra * c);
    return out;
  }

  fn wide_input(out, ptr, width) {
    let sign = load(ptr);
    wide_split(out, load(ptr + 1), load(ptr + 2), load(ptr + 3), width);
    if (sign != 0) {
      wide_linear(out, out, 0 - 1, out, 0);
    }
    return out;
  }

  fn wide_unit(out, precision, width) {
    let high = 0;
    if (precision == width) {
      high = 1;
    }
    return wide_split(out, power(width, precision), high, 0, width);
  }

  -- Test x >= factor * y, propagating the signed carry once per digit.
  fn wide_ge(x, y, factor, width) {
    let t = load(x) - factor * load(y);
    let i = 1;
    while (i < 5) {
      t = carry(t, load(x + i) - factor * load(y + i), width);
      i = i + 1;
    }
    if (t < power(width, width - 1)) {
      return 1;
    }
    return 0;
  }

  fn wide_abs(out, x, width) {
    let a = 1;
    if (wide_ge(x, x, 0, width) == 0) {
      a = 0 - 1;
    }
    return wide_linear(out, x, a, x, 0);
  }

  fn wide_max(out, x, y, width) {
    if (wide_ge(x, y, 1, width) == 1) {
      return wide_linear(out, x, 1, x, 0);
    }
    return wide_linear(out, y, 1, y, 0);
  }

  fn wide_div(x, den, bits, width) {
    let z = power(width, bits);
    let lo = 0 - z;
    let step = z + z;
    let rounds = bits + 2;
    while (rounds != 0) {
      let mid = lo + step;
      if (wide_ge(x, den, mid, width) == 1) {
        lo = mid;
      }
      step = step >> 1;
      rounds = rounds - 1;
    }
    return lo;
  }
}

end NormANN.Source.Algorithm
