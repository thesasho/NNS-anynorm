import NormANN.Source.Algorithm.Sample

namespace NormANN.Source.Algorithm

def tree : Bundle := ram_module Tree after sampling {
  fn enqueue(node, src, dst, len, cursor, next) {
    store(node, src);
    store(node + 1, dst);
    store(node + 2, len);
    store(node + 3, cursor);
    store(node + 4, next);
    return node;
  }

  fn quota(len) {
    if (len == 0) {
      return 1;
    }
    return 4 * len - 1;
  }

  fn fork(ctx, node, src, dst, cursor, next, tag) {
    let x = load(node);
    let y = load(node + 1);
    let anchor = load(node + 2);
    let sample = load(ctx + 11);
    let stride = 3 + sample;
    let left = node + stride;
    let right = left + stride * quota(x);
    let child = cursor + load(ctx + 10) * (1 + sample);
    store(node, tag);
    store(node + 1, anchor);
    store(node + 2, right);
    enqueue(right, dst + x, src + x, y, child, next);
    return enqueue(left, dst, src, x, child, right);
  }

  fn process(ctx, node) {
    let src = load(node);
    let dst = load(node + 1);
    let len = load(node + 2);
    let cursor = load(node + 3);
    let next = load(node + 4);
    if (len == 1) {
      store(node, 1);
      store(node + 1, load(src));
      return next;
    }
    if (1 < len) {
      let tag = sample_node(ctx, src, len, dst, node, cursor);
      if (tag != 0) {
        return fork(ctx, node, src, dst, cursor, next, tag);
      }
    }
    store(node, 0);
    return next;
  }

  fn grow(ctx, head) {
    while (head != 0) {
      head = process(ctx, head);
    }
    return 0;
  }
}

end NormANN.Source.Algorithm
