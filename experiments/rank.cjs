'use strict';
const assert = require('node:assert/strict');

const N = 500n, D = 4n * N ** 3n, Q = 1000000n, S = 10n ** 15n;
const max = (a, b) => a > b ? a : b;
const cube = i => (i + 1n) ** 4n - i ** 4n;

// Returns S times an affine minorant at a=B/1000. A/1000 selects its tangency point.
function bound(A, B) {
  let inv = 0n, signed = 0n;
  for (let j = 0n; j < N; j++) {
    inv += S * j * D / (N * N * (D + 3n * (j + 1n) ** 3n));
    if (25n * j >= 23n * N) continue;
    for (let i = 0n; i < j; i++) {
      const U = cube(i) + cube(j),
        L = 4n * (i ** 3n + j ** 3n),
        H = 4n * ((i + 1n) ** 3n + (j + 1n) ** 3n);
      inv += S * D / (N * N * (D - cube(j) + cube(i)));
      if (H > D && L <= D) continue;
      // Integer candidate slopes; all comparisons are exact at A.
      const qs = H <= D
        ? [
          Q * D / (2n * H),
          500n * Q * D / (A * (D - U)),
          (2000n - A) * Q * D / (2n * (A * (D - U) + 2n * (1000n - A) * H)),
        ]
        : [
          Q * D / (2n * (L - D)),
          (1000n + A) * Q * D / (2n * (A * (U - D) + 2n * (1000n - A) * D)),
          (2000n * (L - D) - (1000n - A) * L) * Q * D / (2n * A * (U - D) * (L - D)),
        ];
      let best = 0n, val = 0n;
      for (const q of qs) {
        if (q <= 0n) continue;
        const loss = H <= D
          ? max(0n, 2n * q * q * H - q * Q * D)
          : max((q * Q * D * L + (L - D) - 1n) / (L - D), (q * Q + 2n * q * q) * D);
        const line = b =>
          (H <= D
            ? 1000n * q * Q * D + b * q * q * (U - D)
            : 2000n * q * Q * D - b * q * q * (U - D))
          - (1000n - b) * loss;
        if (line(A) > best) {
          best = line(A);
          val = line(B);
        }
      }
      signed += val;
    }
  }
  // T^3 <= (3/(16a))^2 * (2/25), scaled by S^3.
  let T = 0n;
  let hi = S;
  while (hi - T > 1n) {
    const m = (hi + T) / 2n;
    if (m ** 3n * 256n * A * A * 25n <= S ** 3n * 9n * 1000000n * 2n) T = m;
    else hi = m;
  }
  const tail = 9n * T * 1019n * (63n * 625n + 21n * 25n - 8n) * (5n * A - 2n * B) / (1000n * 63n * 625n * 3n * A)
    - (2n * S + 22n) / 23n - S / 1250n;
  return inv * (2n * A - B) * 1000n / (A * A)
    + signed * S / (N * N * 1000n * Q * Q * D)
    - 1n
    + tail;
}

// b = 13/10: validate the tail cut, coefficient and integrated error.
assert(16n*13n**3n*10n**3n >= 9n*(13n**6n-10n**6n));
assert(2n*10n**3n*13n**6n + 2n*10n**9n <= 9n*13n**9n/8n);
const den = 80n*13n**8n;
const num = 117n*13n**8n + 8000n*13n**6n + 20n*10n**8n;
assert((1000n*num)**3n*256n >= (1019n*den)**3n*27n*9n);
assert(1250n*3n*2n**3n*25n**5n <= 4n*23n**8n);

for (const [A, B] of [[960n, 0n], [960n, 965n], [970n, 965n], [970n, 1000n]]) {
  const v = bound(A, B);
  console.log({ A, B, v });
  assert(v * 4n * 1133n ** 3n > 15n * 1000n ** 3n * S);
}
