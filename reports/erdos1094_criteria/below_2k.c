/* Erdős #1094 / Erdős–Selfridge function g(k): the range k+2 <= n < 2k.
 *
 * For 2 <= k <= K and every n with k+2 <= n < 2k, look for a prime p <= k dividing C(n,k).
 * By Kummer's theorem p does not divide C(n,k) exactly when adding k and m = n-k in base p
 * produces no carry.  For p = 2 this means k AND m = 0, so only the submasks m of the zero
 * bits of k are enumerated; each is then tested against the odd primes p <= k in increasing
 * order.  Every pair (n,k) for which no prime p <= k divides C(n,k) is printed.
 *
 * Expected output (Ecklund 1969: C(n,m) with n >= 2m has a prime factor <= n/2 except C(7,3)):
 * the single pair n=7 k=4.
 *
 *   gcc -O2 -fopenmp -o below_2k below_2k.c && ./below_2k 10000000
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int nocarry(uint32_t a, uint32_t b, uint32_t p) {
    while (a && b) {
        if (a % p + b % p >= p) return 0;
        a /= p; b /= p;
    }
    return 1;
}

int main(int argc, char **argv) {
    uint32_t K = argc > 1 ? (uint32_t)strtoul(argv[1], 0, 10) : 100000;
    char *sieve = calloc(K + 1, 1);
    uint32_t *pr = malloc(sizeof(uint32_t) * (K / 2 + 10)), np = 0;
    for (uint32_t i = 2; i <= K; i++) {
        if (!sieve[i]) { if (i > 2) pr[np++] = i; for (uint64_t j = (uint64_t)i * i; j <= K; j += i) sieve[j] = 1; }
    }
    unsigned long long tested = 0, found = 0, maxdepth = 0;
    #pragma omp parallel for schedule(dynamic, 4096) reduction(+:tested,found) reduction(max:maxdepth)
    for (uint32_t k = 2; k <= K; k++) {
        int L = 32 - __builtin_clz(k);
        uint32_t mask = (~k) & ((1u << L) - 1);
        for (uint32_t m = mask; m >= 2; m = (m - 1) & mask) {   /* m < k automatically */
            tested++;
            uint32_t i = 0;
            while (i < np && pr[i] <= k && nocarry(k, m, pr[i])) i++;
            if (i > maxdepth) maxdepth = i;
            if (i >= np || pr[i] > k) {
                found++;
                #pragma omp critical
                printf("GOOD n=%u k=%u (no prime <= k divides C(n,k))\n", k + m, k);
            }
            if (m == 0) break;
        }
    }
    printf("DONE 2 <= k <= %u, k+2 <= n < 2k: %llu pairs without a binary carry tested, %llu good pairs, "
           "at most %llu odd primes needed\n", K, tested, found, maxdepth + 1);
    return 0;
}
