"""Draw the three figures of the paper into ../figures as PDF and PNG."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

BLUE, ORANGE, GREEN, GREY, PURPLE = "#0072B2", "#D55E00", "#009E73", "#555555", "#CC79A7"
plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": True,
    "legend.framealpha": 0.92,
    "legend.edgecolor": "#CCCCCC",
    "pdf.fonttype": 42,
})


def save(fig, name):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def theta_diam_numpy(lengths, edge_conductances):
    n = 2 + sum(L - 1 for L in lengths)
    Lmat = np.zeros((n, n), dtype=float)
    idx = 2
    ptr = 0
    for L in lengths:
        prev = 0
        for r in range(L):
            nxt = 1 if r == L - 1 else idx
            if r < L - 1:
                idx += 1
            c = float(edge_conductances[ptr])
            ptr += 1
            Lmat[prev, prev] += c
            Lmat[nxt, nxt] += c
            Lmat[prev, nxt] -= c
            Lmat[nxt, prev] -= c
            prev = nxt
    invLg = np.linalg.inv(Lmat[1:, 1:])
    max_r = 0.0
    for u in range(n):
        for v in range(u + 1, n):
            if u == 0:
                r = float(invLg[v - 1, v - 1])
            else:
                r = float(invLg[u - 1, u - 1] + invLg[v - 1, v - 1] - 2.0 * invLg[u - 1, v - 1])
            if r > max_r:
                max_r = r
    return max_r, float(invLg[0, 0])


def fig1_phase_transition():
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.4, 3.15))

    rho1 = np.linspace(0.25, 1.0, 200)
    rho2 = np.linspace(1.0, 2.2, 200)
    d_bal = 0.5 * (rho1 ** 2 + 1.0)
    d_bal_naive = 0.5 * (rho2 ** 2 + 1.0)
    d_dom = 0.25 * (rho2 + 1.0) ** 2

    ax.axvspan(0.2, 1.0, color=BLUE, alpha=0.08, lw=0)
    ax.axvspan(1.0, 2.25, color=ORANGE, alpha=0.08, lw=0)
    ax.plot(rho1, d_bal, color=BLUE, lw=1.8, label=r"Balanced $(A^2 + B^2)/(2B^2)$")
    ax.plot(rho2, d_bal_naive, color=BLUE, lw=1.1, ls="--", alpha=0.8, label=r"Naive balanced continuation")
    ax.plot(rho2, d_dom, color=ORANGE, lw=1.8, label=r"Dominant $(A + B)^2/(4B^2)$")
    ax.axvline(1.0, color=GREY, lw=0.9, ls=":")

    # Discrete Theta graphs along the curve
    pts_bal = [[6, 6, 6], [8, 8, 6], [8, 8, 6]]
    pts_all = [[6, 6, 6], [8, 8, 6], [8, 8, 4], [10, 8, 6], [12, 8, 6], [14, 8, 6], [16, 8, 6], [18, 8, 6], [20, 8, 6]]
    for Ls in pts_all:
        A = Ls[0]
        B = np.sqrt(sum(x * x for x in Ls[1:]))
        r = A / B
        val = 0.5 * (r ** 2 + 1.0) if r <= 1.0 else 0.25 * (r + 1.0) ** 2
        if Ls == [10, 8, 6]:
            ax.plot(r, val, "D", ms=6.0, color="black", zorder=5)
        else:
            col = BLUE if r < 1.0 else ORANGE
            ax.plot(r, val, "o", ms=4.2, color=col, zorder=4)

    ax.annotate(
        r"$(10,8,6)$ boundary" + "\n" + r"$(A=B,\;D/B^2=1)$",
        xy=(1.0, 1.0), xytext=(1.22, 0.72),
        fontsize=8.2, ha="left", va="center",
        arrowprops={"arrowstyle": "->", "color": "black", "lw": 0.9},
    )
    ax.set_xlim(0.2, 2.25)
    ax.set_ylim(0.35, 3.65)
    ax.set_xlabel(r"branch-length ratio $A / B$")
    ax.set_ylabel(r"normalized diameter $D(A,B) / B^2$")
    ax.set_title(r"(a) Two-regime minimax value", fontsize=9.8)
    ax.legend(loc="upper left", fontsize=7.6)

    # Right panel: optimal branch-1 budget b_1 and tail budget 1 - b_1
    b1_bal = (rho1 ** 2) / (rho1 ** 2 + 1.0)
    b1_dom = rho2 / (rho2 + 1.0)
    rho_all = np.concatenate([rho1, rho2[1:]])
    b1_all = np.concatenate([b1_bal, b1_dom[1:]])
    btail_all = 1.0 - b1_all

    bx.axvspan(0.2, 1.0, color=BLUE, alpha=0.08, lw=0)
    bx.axvspan(1.0, 2.25, color=ORANGE, alpha=0.08, lw=0)
    bx.plot(rho_all, b1_all, color=ORANGE, lw=1.8, label=r"Longest branch $b_1$")
    bx.plot(rho_all, btail_all, color=BLUE, lw=1.8, ls="-.", label=r"Remaining branches $1 - b_1$")
    bx.axvline(1.0, color=GREY, lw=0.9, ls=":")
    bx.plot(1.0, 0.5, "D", ms=5.5, color="black", zorder=5)
    bx.annotate(
        r"slope kink at $A=B$:" + "\n" + r"$1/2 \to 1/4$ in $A/B$",
        xy=(1.0, 0.5), xytext=(1.08, 0.17),
        fontsize=8.0, ha="left", va="center",
        arrowprops={"arrowstyle": "->", "color": "black", "lw": 0.9},
    )
    bx.set_xlim(0.2, 2.25)
    bx.set_ylim(0.0, 1.18)
    bx.set_xlabel(r"branch-length ratio $A / B$")
    bx.set_ylabel(r"optimal conductance budget")
    bx.set_title(r"(b) Branch budget split across transition", fontsize=9.8)
    bx.legend(loc="upper center", ncol=1, fontsize=7.8)

    fig.tight_layout(w_pad=2.2)
    save(fig, "fig1_phase_transition")


def fig2_theta_geometry_and_tent():
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.4, 3.15))

    # Left: schematic of Theta(4, 2, 2)
    s_pos = np.array([0.0, 0.0])
    t_pos = np.array([4.0, 0.0])
    # Branch 1 (top, L1=4): x = 1, 2, 3
    b1_x = [0.0, 1.0, 2.0, 3.0, 4.0]
    b1_y = [0.0, 0.92, 1.25, 0.92, 0.0]
    # Branch 2 (middle, L2=2): x = 2
    b2_x = [0.0, 2.0, 4.0]
    b2_y = [0.0, 0.0, 0.0]
    # Branch 3 (bottom, L3=2): x = 2
    b3_x = [0.0, 2.0, 4.0]
    b3_y = [0.0, -1.0, 0.0]

    ax.plot(b1_x, b1_y, color=ORANGE, lw=2.2, zorder=1, label=r"$B_1$ ($L_1=4,\;c_1=(4+2\sqrt{2})^{-1}$)")
    ax.plot(b2_x, b2_y, color=BLUE, lw=1.7, zorder=1, label=r"$B_2, B_3$ ($L_{2,3}=2,\;c_{2,3}=[\sqrt{2}(4+2\sqrt{2})]^{-1}$)")
    ax.plot(b3_x, b3_y, color=BLUE, lw=1.7, zorder=1)

    # Vertices
    for px, py in zip(b1_x[1:-1], b1_y[1:-1]):
        ax.plot(px, py, "o", ms=5.5, color="white", markeredgecolor=ORANGE, markeredgewidth=1.4, zorder=3)
    ax.plot(2.0, 1.25, "o", ms=7.2, color=ORANGE, markeredgecolor="black", markeredgewidth=0.9, zorder=4)
    ax.plot(2.0, 0.0, "o", ms=7.2, color=BLUE, markeredgecolor="black", markeredgewidth=0.9, zorder=4)
    ax.plot(2.0, -1.0, "o", ms=7.2, color=BLUE, markeredgecolor="black", markeredgewidth=0.9, zorder=4)
    ax.plot([0.0, 4.0], [0.0, 0.0], "s", ms=6.8, color="black", zorder=5)

    ax.text(-0.22, 0.0, r"$s$", fontsize=10, ha="right", va="center", fontweight="bold")
    ax.text(4.22, 0.0, r"$t$", fontsize=10, ha="left", va="center", fontweight="bold")
    ax.text(2.0, 1.44, r"$m_1$ ($\phi = +T_1$)", fontsize=8.4, ha="center", va="bottom")
    ax.text(2.12, 0.14, r"$m_2$ ($\phi = -T_2$)", fontsize=8.4, ha="left", va="bottom")
    ax.text(2.0, -1.22, r"$m_3$ ($\phi = 0$)", fontsize=8.4, ha="center", va="top")

    ax.set_xlim(-0.7, 4.7)
    ax.set_ylim(-1.55, 2.85)
    ax.set_xticks([])
    ax.set_yticks([])
    for spn in ax.spines.values():
        spn.set_visible(False)
    ax.set_title(r"(a) Optimal $\Theta(4,2,2)$ network & midpoints", fontsize=9.8)
    ax.legend(loc="upper center", fontsize=7.5)

    # Right: Hop-linear Dirichlet tent on branches 1 and 2 + pair resistance slice
    u = np.linspace(0.0, 1.0, 201)
    # Tent scaled by T_1 = 4*(4+sqrt(8)) and T_2 = sqrt(8)*(4+sqrt(8))
    A4, B4 = 4.0, np.sqrt(8.0)
    T1 = A4 * (A4 + B4)
    T2 = B4 * (A4 + B4)
    tent1 = np.where(u <= 0.5, 2.0 * u * T1, 2.0 * (1.0 - u) * T1)
    tent2 = -np.where(u <= 0.5, 2.0 * u * T2, 2.0 * (1.0 - u) * T2)
    bx.plot(u, tent1 / (A4 + B4) ** 2, color=ORANGE, lw=1.8, label=r"Tent $\phi/(T_1 + T_2)$ on $B_1$ ($+T_1$)")
    bx.plot(u, tent2 / (A4 + B4) ** 2, color=BLUE, lw=1.8, ls="--", label=r"Tent $\phi/(T_1 + T_2)$ on $B_2$ ($-T_2$)")
    bx.axhline(0.0, color=GREY, lw=0.8, ls=":")
    bx.plot([0.5, 0.5], [T1 / (A4 + B4) ** 2, -T2 / (A4 + B4) ** 2], color="black", lw=0.9, ls=":")
    bx.plot(0.5, T1 / (A4 + B4) ** 2, "o", ms=5.0, color=ORANGE, markeredgecolor="black", zorder=4)
    bx.plot(0.5, -T2 / (A4 + B4) ** 2, "o", ms=5.0, color=BLUE, markeredgecolor="black", zorder=4)
    bx.text(0.54, 0.08, r"jump $= 1$", fontsize=8.3, ha="left", va="bottom")

    bx.set_xlim(0.0, 1.0)
    bx.set_ylim(-0.78, 1.15)
    bx.set_xlabel(r"fractional branch coordinate $x = r / L_i$")
    bx.set_ylabel(r"normalized tent potential $\phi / (T_1 + T_2)$")
    bx.set_title(r"(b) Hop-linear test tent on $(B_1, B_2)$", fontsize=9.8)
    bx.legend(loc="upper right", fontsize=7.5)

    fig.tight_layout(w_pad=2.2)
    save(fig, "fig2_theta_geometry_and_tent")


def fig3_simplex_and_tilt_odd():
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.4, 3.15))

    # Left: pole-tilt plateau vs R_eff(s,t) on Theta(4,2,2)
    Ls = [4, 2, 2]
    A4, B4 = 4.0, np.sqrt(8.0)
    opt = (A4 + B4) ** 2 / 4.0
    budgets = [A4 / (A4 + B4), 4.0 / (B4 * (A4 + B4)), 4.0 / (B4 * (A4 + B4))]
    etas = np.linspace(-0.55, 0.55, 221)
    diams = []
    rsts = []
    for eta in etas:
        c = []
        for L, b in zip(Ls, budgets):
            c.extend([(1.0 + eta) * b / L] * (L // 2) + [(1.0 - eta) * b / L] * (L // 2))
        d, rst = theta_diam_numpy(Ls, c)
        diams.append(d / opt)
        rsts.append(rst)
    rst0 = rsts[len(etas) // 2]
    rst_norm = np.array(rsts) / rst0

    ax.plot(etas, diams, color=BLUE, lw=1.9, label=r"$\mathrm{diam}_R(\eta) / \mathrm{diam}_R^*$")
    ax.plot(etas, rst_norm, color=ORANGE, lw=1.7, ls="--", label=r"$R_{\mathrm{eff}}(s,t;\eta) / R_{\mathrm{eff}}(s,t;0)$")
    ax.axhline(1.0, color=GREY, lw=0.8, ls=":")
    ax.plot(0.0, 1.0, "o", ms=5.2, color="black", zorder=5)
    ax.set_xlim(-0.58, 0.58)
    ax.set_ylim(0.95, 1.78)
    ax.set_xlabel(r"pole-tilt asymmetry $\eta$")
    ax.set_ylabel(r"ratio to $\eta=0$ value")
    ax.set_title(r"(a) Optimal plateau vs. pole resistance", fontsize=9.8)
    ax.legend(loc="upper center", fontsize=7.6)

    # Right: odd Theta(3,3,3) symmetric family vs alpha = 3 * c_mid
    alphas = np.linspace(0.18, 0.44, 220)
    d_odd = []
    for a in alphas:
        c_out = (1.0 - a) / 6.0
        c_mid = a / 3.0
        d, _ = theta_diam_numpy([3, 3, 3], [c_out, c_mid, c_out] * 3)
        d_odd.append(d)

    bx.axhline(13.5, color=GREY, lw=1.2, ls="--", label=r"Even formula $S/2 = 13.5$")
    bx.plot(alphas, d_odd, color=GREEN, lw=1.9, label=r"$\Theta(3,3,3)$ symmetric $(c_{\mathrm{out}}, c_{\mathrm{mid}})$")
    bx.plot(1.0 / 3.0, 13.0, "o", ms=5.5, color=BLUE, zorder=5, label=r"Uniform $c_e=1/9$ ($\mathrm{diam}_R = 13$)")
    bx.plot(0.3, 5170.0 / 399.0, "D", ms=5.2, color=ORANGE, zorder=6, label=r"$(7/60, 1/10)$ ($\mathrm{diam}_R = 5170/399$)")

    bx.set_xlim(0.16, 0.46)
    bx.set_ylim(12.82, 15.10)
    bx.set_xlabel(r"middle-edge budget share $\alpha = 3 c_{\mathrm{mid}}$")
    bx.set_ylabel(r"$\mathrm{diam}_R(\Theta(3,3,3), c)$")
    bx.set_title(r"(b) Odd-length breakdown on $\Theta(3,3,3)$", fontsize=9.8)
    bx.legend(loc="upper center", fontsize=7.2)

    fig.tight_layout(w_pad=2.2)
    save(fig, "fig3_simplex_and_tilt_odd")


if __name__ == "__main__":
    fig1_phase_transition()
    fig2_theta_geometry_and_tent()
    fig3_simplex_and_tilt_odd()
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))
