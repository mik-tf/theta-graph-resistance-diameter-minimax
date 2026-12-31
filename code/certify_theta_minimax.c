#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_K 8
#define MAX_V 32

typedef __int128 i128;

typedef struct {
    int64_t p;
    int64_t q;
    int64_t d;
} QSqrt;

static i128 abs128(i128 x) {
    return x < 0 ? -x : x;
}

static i128 gcd128(i128 a, i128 b) {
    a = abs128(a);
    b = abs128(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static int64_t checked_i64(i128 x, const char *ctx) {
    if (x > (i128)INT64_MAX || x < (i128)INT64_MIN) {
        fprintf(stderr, "OVERFLOW in %s\n", ctx);
        exit(2);
    }
    return (int64_t)x;
}

static QSqrt q_norm(i128 p, i128 q, i128 d, int64_t d0) {
    if (d == 0) {
        fprintf(stderr, "ZERO DENOMINATOR in q_norm\n");
        exit(2);
    }
    if (d0 == 1) {
        p = p + q;
        q = 0;
    }
    if (d < 0) {
        p = -p;
        q = -q;
        d = -d;
    }
    if (p == 0 && q == 0) {
        QSqrt z = {0, 0, 1};
        return z;
    }
    i128 g = gcd128(gcd128(p, q), d);
    p /= g;
    q /= g;
    d /= g;
    QSqrt out;
    out.p = checked_i64(p, "q_norm.p");
    out.q = checked_i64(q, "q_norm.q");
    out.d = checked_i64(d, "q_norm.d");
    return out;
}

static QSqrt q_int(int64_t n) {
    QSqrt r = {n, 0, 1};
    return r;
}

static QSqrt q_add(QSqrt a, QSqrt b, int64_t d0) {
    i128 p = (i128)a.p * b.d + (i128)b.p * a.d;
    i128 q = (i128)a.q * b.d + (i128)b.q * a.d;
    i128 d = (i128)a.d * b.d;
    return q_norm(p, q, d, d0);
}

static QSqrt q_sub(QSqrt a, QSqrt b, int64_t d0) {
    i128 p = (i128)a.p * b.d - (i128)b.p * a.d;
    i128 q = (i128)a.q * b.d - (i128)b.q * a.d;
    i128 d = (i128)a.d * b.d;
    return q_norm(p, q, d, d0);
}

static QSqrt q_mul(QSqrt a, QSqrt b, int64_t d0) {
    i128 p = (i128)a.p * b.p + (i128)d0 * (i128)a.q * b.q;
    i128 q = (i128)a.p * b.q + (i128)a.q * b.p;
    i128 d = (i128)a.d * b.d;
    return q_norm(p, q, d, d0);
}

static QSqrt q_div(QSqrt a, QSqrt b, int64_t d0) {
    i128 denom_norm = (i128)b.p * b.p - (i128)d0 * (i128)b.q * b.q;
    if (denom_norm == 0) {
        fprintf(stderr, "DIVISION BY ZERO in q_div\n");
        exit(2);
    }
    i128 p = ((i128)a.p * b.p - (i128)d0 * (i128)a.q * b.q) * b.d;
    i128 q = ((i128)a.q * b.p - (i128)a.p * b.q) * b.d;
    i128 d = denom_norm * a.d;
    return q_norm(p, q, d, d0);
}

static int q_sign(QSqrt a, int64_t d0) {
    if (a.p == 0 && a.q == 0) {
        return 0;
    }
    if (d0 == 1 || a.q == 0) {
        return a.p > 0 ? 1 : -1;
    }
    if (a.p >= 0 && a.q >= 0) {
        return 1;
    }
    if (a.p <= 0 && a.q <= 0) {
        return -1;
    }
    i128 p2 = (i128)a.p * a.p;
    i128 dq2 = (i128)d0 * (i128)a.q * a.q;
    if (a.p > 0) {
        return p2 > dq2 ? 1 : -1;
    } else {
        return dq2 > p2 ? 1 : -1;
    }
}

static int q_cmp(QSqrt a, QSqrt b, int64_t d0) {
    return q_sign(q_sub(a, b, d0), d0);
}

static int q_eq(QSqrt a, QSqrt b, int64_t d0) {
    return q_cmp(a, b, d0) == 0;
}

static void factor_sqrt(int64_t n, int64_t *s_out, int64_t *d0_out) {
    int64_t s = 1;
    int64_t d0 = n;
    for (int64_t f = 2; f * f <= d0; f++) {
        while (d0 % (f * f) == 0) {
            d0 /= (f * f);
            s *= f;
        }
    }
    *s_out = s;
    *d0_out = d0;
}

/* Solve grounded Laplacian L_g X = I on n_g vertices (s=0 grounded),
 * then return exact resistance diameter across all pairs (u, v) in {0..n_g}. */
static int compute_theta_diam(
    int k, const int L[MAX_K], const QSqrt edge_c[MAX_K][MAX_V],
    int64_t d0, QSqrt *diam_out, int *argmax_u, int *argmax_v
) {
    int n_internal = 0;
    for (int i = 0; i < k; i++) {
        if (L[i] < 1) {
            return -1;
        }
        n_internal += (L[i] - 1);
    }
    int n_g = n_internal + 1; /* 0..n_internal-1 internal, n_internal is t; s is grounded */
    if (n_g >= MAX_V) {
        return -1;
    }

    QSqrt aug[MAX_V][2 * MAX_V];
    for (int r = 0; r < n_g; r++) {
        for (int c = 0; c < 2 * n_g; c++) {
            aug[r][c] = (c == n_g + r) ? q_int(1) : q_int(0);
        }
    }

    int t_idx = n_g - 1;
    int cur = 0;
    for (int i = 0; i < k; i++) {
        int prev = -1; /* -1 denotes grounded pole s */
        for (int e = 0; e < L[i]; e++) {
            int nxt = (e == L[i] - 1) ? t_idx : cur;
            if (e < L[i] - 1) {
                cur++;
            }
            QSqrt w = edge_c[i][e];
            if (q_sign(w, d0) <= 0) {
                return -2;
            }
            if (prev >= 0) {
                aug[prev][prev] = q_add(aug[prev][prev], w, d0);
            }
            if (nxt >= 0) {
                aug[nxt][nxt] = q_add(aug[nxt][nxt], w, d0);
            }
            if (prev >= 0 && nxt >= 0) {
                aug[prev][nxt] = q_sub(aug[prev][nxt], w, d0);
                aug[nxt][prev] = q_sub(aug[nxt][prev], w, d0);
            }
            prev = nxt;
        }
    }

    /* Gauss-Jordan elimination over Q(sqrt(d0)) */
    for (int col = 0; col < n_g; col++) {
        int piv = -1;
        for (int r = col; r < n_g; r++) {
            if (q_sign(aug[r][col], d0) != 0) {
                piv = r;
                break;
            }
        }
        if (piv < 0) {
            return -3;
        }
        if (piv != col) {
            for (int c = 0; c < 2 * n_g; c++) {
                QSqrt tmp = aug[col][c];
                aug[col][c] = aug[piv][c];
                aug[piv][c] = tmp;
            }
        }
        QSqrt diag = aug[col][col];
        for (int c = 0; c < 2 * n_g; c++) {
            aug[col][c] = q_div(aug[col][c], diag, d0);
        }
        for (int r = 0; r < n_g; r++) {
            if (r == col || q_sign(aug[r][col], d0) == 0) {
                continue;
            }
            QSqrt f = aug[r][col];
            for (int c = 0; c < 2 * n_g; c++) {
                QSqrt prod = q_mul(f, aug[col][c], d0);
                aug[r][c] = q_sub(aug[r][c], prod, d0);
            }
        }
    }

    /* Compute max effective resistance over all vertex pairs (u, v) including s (-1) */
    QSqrt best = q_int(0);
    int bu = -1, bv = -1;
    for (int u = -1; u < n_g; u++) {
        for (int v = u + 1; v < n_g; v++) {
            QSqrt r_uv;
            if (u == -1) {
                r_uv = aug[v][n_g + v];
            } else {
                QSqrt two_uv = q_mul(q_int(2), aug[u][n_g + v], d0);
                r_uv = q_sub(q_add(aug[u][n_g + u], aug[v][n_g + v], d0), two_uv, d0);
            }
            if (q_cmp(r_uv, best, d0) > 0) {
                best = r_uv;
                bu = u;
                bv = v;
            }
        }
    }
    *diam_out = best;
    *argmax_u = bu;
    *argmax_v = bv;
    return 0;
}

/* Verify Theorem 1 on an even Theta graph; returns 0 on PASS, nonzero on rejection/mismatch */
static int certify_even_theta(
    const char *label, int k, const int L[MAX_K],
    int64_t perturb_num, int64_t perturb_den, int sym_half_perturb, int print_ok
) {
    if (k < 3 || k > MAX_K) {
        return 10;
    }
    for (int i = 0; i < k; i++) {
        if (L[i] < 2 || (L[i] % 2) != 0) {
            if (print_ok) {
                printf("REJECT %s: odd or invalid branch length L[%d]=%d\n", label, i, L[i]);
            }
            return 11;
        }
        if (i > 0 && L[i] > L[i - 1]) {
            return 12;
        }
    }

    int64_t A = L[0];
    int64_t B2 = 0;
    for (int i = 1; i < k; i++) {
        B2 += (int64_t)L[i] * L[i];
    }
    int64_t S = A * A + B2;
    int64_t s_fac = 1, d0 = 1;
    factor_sqrt(B2, &s_fac, &d0);

    int balanced = (A * A <= B2);
    QSqrt B_val = q_norm(0, s_fac, 1, d0); /* sqrt(B2) = s_fac * sqrt(d0) */
    QSqrt A_val = q_int(A);
    QSqrt A_plus_B = q_add(A_val, B_val, d0);

    QSqrt predicted;
    if (balanced) {
        predicted = q_norm(S, 0, 2, d0);
    } else {
        QSqrt sq = q_mul(A_plus_B, A_plus_B, d0);
        predicted = q_div(sq, q_int(4), d0);
    }

    QSqrt edge_c[MAX_K][MAX_V];
    QSqrt total_c = q_int(0);
    for (int i = 0; i < k; i++) {
        QSqrt ci;
        if (balanced) {
            ci = q_norm(L[i], 0, S, d0);
        } else if (i == 0) {
            ci = q_div(q_int(1), A_plus_B, d0);
        } else {
            QSqrt denom = q_mul(B_val, A_plus_B, d0);
            ci = q_div(q_int(L[i]), denom, d0);
        }
        for (int e = 0; e < L[i]; e++) {
            edge_c[i][e] = ci;
        }
    }

    /* Optional mutant perturbations while preserving unit total conductance */
    if (perturb_num != 0) {
        QSqrt delta = q_norm(perturb_num, 0, perturb_den, d0);
        if (sym_half_perturb) {
            /* Symmetric perturbation on branch 0 (if L[0] >= 4): [c+d, c-d, c-d, c+d] */
            if (L[0] < 4) {
                return 13;
            }
            edge_c[0][0] = q_add(edge_c[0][0], delta, d0);
            edge_c[0][1] = q_sub(edge_c[0][1], delta, d0);
            edge_c[0][2] = q_sub(edge_c[0][2], delta, d0);
            edge_c[0][3] = q_add(edge_c[0][3], delta, d0);
        } else {
            /* Shift branch budget from branch 0 to branch 1 */
            edge_c[0][0] = q_add(edge_c[0][0], delta, d0);
            edge_c[1][0] = q_sub(edge_c[1][0], delta, d0);
        }
    }

    for (int i = 0; i < k; i++) {
        for (int e = 0; e < L[i]; e++) {
            total_c = q_add(total_c, edge_c[i][e], d0);
        }
    }
    if (!q_eq(total_c, q_int(1), d0)) {
        return 14;
    }

    QSqrt actual;
    int bu = -1, bv = -1;
    int rc = compute_theta_diam(k, L, edge_c, d0, &actual, &bu, &bv);
    if (rc != 0) {
        return 15;
    }

    int match = q_eq(actual, predicted, d0);
    if (print_ok) {
        printf("%-14s regime=%-9s d0=%lld pred=(%lld + %lld sqrt(%lld))/%lld actual=(%lld + %lld sqrt(%lld))/%lld pair=(%d,%d) %s\n",
               label,
               balanced ? (A * A == B2 ? "boundary" : "balanced") : "dominant",
               (long long)d0,
               (long long)predicted.p, (long long)predicted.q, (long long)d0, (long long)predicted.d,
               (long long)actual.p, (long long)actual.q, (long long)d0, (long long)actual.d,
               bu, bv,
               match ? "PASS" : "MISMATCH");
    }
    if (!match) {
        if (perturb_num != 0) {
            return (sym_half_perturb ? 22 : 21);
        }
        return 1;
    }
    return 0;
}

static int run_selftest(void) {
    printf("=== SELFTEST (MT-424 paired control vs mutants) ===\n");

    /* 1. Unsabotaged control: Theta(6,4,4,2) passes exact theorem certification */
    int L_ctrl[MAX_K] = {6, 4, 4, 2};
    int rc_ctrl = certify_even_theta("control_6_4_4_2", 4, L_ctrl, 0, 1, 0, 1);
    if (rc_ctrl != 0) fprintf(stderr, "SELFTEST FAIL: unsabotaged control failed (rc=%d)\n", rc_ctrl);
    if (rc_ctrl != 0) return 1;

    /* 2. Sabotage mutant A: shifted branch budget on Theta(2,2,2) must FAIL equality (rc=21) */
    int L_m1[MAX_K] = {2, 2, 2};
    int rc_m1 = certify_even_theta("mutant_budget_shift", 3, L_m1, 1, 60, 0, 1);
    if (rc_m1 != 21) fprintf(stderr, "SELFTEST FAIL: sabotaged budget shift expected rc=21, got rc=%d\n", rc_m1);
    if (rc_m1 == 0 || rc_m1 != 21) return 1;

    /* 3. Sabotage mutant B: symmetric half-branch perturbation on Theta(4,4,4) must FAIL (rc=22) */
    int L_m2[MAX_K] = {4, 4, 4};
    int rc_m2 = certify_even_theta("mutant_sym_4_4_4", 3, L_m2, 1, 100, 1, 1);
    if (rc_m2 != 22) fprintf(stderr, "SELFTEST FAIL: sabotaged sym perturbation expected rc=22, got rc=%d\n", rc_m2);
    if (rc_m2 == 0 || rc_m2 != 22) return 1;

    /* 4. Sabotage mutant C: odd branch length Theta(3,3,3) must be REJECTED (rc=11) */
    int L_odd[MAX_K] = {3, 3, 3};
    int rc_odd = certify_even_theta("mutant_odd_3_3_3", 3, L_odd, 0, 1, 0, 1);
    if (rc_odd != 11) fprintf(stderr, "SELFTEST FAIL: odd Theta(3,3,3) expected rc=11, got rc=%d\n", rc_odd);
    if (rc_odd == 0 || rc_odd != 11) return 1;

    /* Independently verify odd Theta(3,3,3) with uniform c=1/9 attains 13 < 27/2 */
    QSqrt edge_odd[MAX_K][MAX_V];
    for (int i = 0; i < 3; i++) {
        for (int e = 0; e < 3; e++) {
            edge_odd[i][e] = q_norm(1, 0, 9, 1);
        }
    }
    QSqrt diam_odd;
    int ou = -1, ov = -1;
    if (compute_theta_diam(3, L_odd, edge_odd, 1, &diam_odd, &ou, &ov) != 0) {
        return 1;
    }
    if (!q_eq(diam_odd, q_int(13), 1) || q_cmp(diam_odd, q_norm(27, 0, 2, 1), 1) >= 0) {
        fprintf(stderr, "SELFTEST FAIL: odd Theta(3,3,3) uniform check failed\n");
        return 1;
    }
    printf("ODD_CONTRAST Theta(3,3,3) uniform diam=(%lld/%lld) < S/2=(27/2) PASS\n",
           (long long)diam_odd.p, (long long)diam_odd.d);
    printf("SELFTEST_OK: control passed, all 3 mutants rejected\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }

    struct {
        const char *name;
        int k;
        int L[MAX_K];
    } cases[] = {
        {"Theta(2,2,2)", 3, {2, 2, 2}},
        {"Theta(4,4,4)", 3, {4, 4, 4}},
        {"Theta(4,2,2)", 3, {4, 2, 2}},
        {"Theta(6,2,2)", 3, {6, 2, 2}},
        {"Theta(8,2,2)", 3, {8, 2, 2}},
        {"Theta(10,8,6)", 3, {10, 8, 6}},
        {"Theta(6,4,4,2)", 4, {6, 4, 4, 2}},
        {"Theta(8,2,2,2)", 4, {8, 2, 2, 2}},
    };
    int n_cases = (int)(sizeof(cases) / sizeof(cases[0]));
    for (int i = 0; i < n_cases; i++) {
        int rc = certify_even_theta(cases[i].name, cases[i].k, cases[i].L, 0, 1, 0, 1);
        if (rc != 0) {
            fprintf(stderr, "FAIL on %s (rc=%d)\n", cases[i].name, rc);
            return 1;
        }
    }
    if (run_selftest() != 0) {
        return 1;
    }
    printf("ALL_CERTIFICATES_PASS\n");
    return 0;
}
