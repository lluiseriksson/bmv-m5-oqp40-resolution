"""
Generate publication-grade vector PDF figures for the Cycle 43 paper:
  1. paper/fig_oqp40_grid.pdf             -- Complete (n, m) Frontier Map showing 100% OQP #40 resolution for n + m <= 10!
  2. paper/fig_schur_slice_and_stability.pdf -- Panel (a): m=5 Tensor-Hadamard & P_cyc vs P_all; Panel (b): Indefinite Hermitian commutator bounds for E_{6,4} & E_{5,4}!
"""
import os, json
from fractions import Fraction
from math import comb
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

os.makedirs("paper", exist_ok=True)
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# ==================== FIGURE 1: (n, m) FRONTIER MAP OF OQP #40 & E_{n,m} ====================
fig, ax = plt.subplots(figsize=(7.2, 5.4))

colors = {
    "hagele":  "#D9E6F2",   # min(n,m) <= 2 (Hagele / Lieb-Seiringer)
    "c39":     "#B8DEC4",   # Cycle 39: m=4, n<=4 (all indefinite B=B*)
    "c42":     "#EBD8F0",   # Cycle 42: m=3, n<=9 (all d >= 1)
    "c43_m4":  "#F59E0B",   # THIS PAPER: E_{5,4}, E_{6,4} (all indefinite B=B*)
    "c43_m5":  "#DC2626",   # THIS PAPER: E_{5,5} (Cha-Lee!), E_{1,5}, E_{2,5}
    "open":    "#F5F5F5",
}

for n in range(1, 10):
    for m in range(1, 10):
        lo, hi = min(n, m), max(n, m)
        if lo <= 2:
            if (n, m) in {(1, 5), (2, 5)}:
                col = colors["c43_m5"]
                txt = f"$E_{{{n},5}}$\n(new)"
                tcol = "white"
                fw = "bold"
            else:
                col = colors["hagele"]
                txt = "$\\min\\leq 2$" if (n == 1 and m == 1) else ""
                tcol = "#2B4C7E"
                fw = "normal"
        elif lo == 3 and hi <= 9:
            col = colors["c42"]
            txt = f"$E_{{{hi},3}}$" if m == 3 else "$L_{3," + str(hi) + "}$"
            tcol = "#5B21B6"
            fw = "normal"
        elif (lo, hi) == (4, 4):
            col = colors["c39"]
            txt = "$E_{4,4}$\n($B=B^*$)"
            tcol = "#065F46"
            fw = "bold"
        elif (lo, hi) == (4, 5):
            col = colors["c43_m4"]
            txt = "$E_{5,4}$\n($B=B^*$)" if (n, m) == (5, 4) else "$L_{4,5}$\n(sym)"
            tcol = "black"
            fw = "bold"
        elif (lo, hi) == (4, 6):
            col = colors["c43_m4"]
            txt = "$E_{6,4}$\n($B=B^*$)" if (n, m) == (6, 4) else "$L_{4,6}$\n(sym)"
            tcol = "black"
            fw = "bold"
        elif (n, m) == (5, 5):
            col = colors["c43_m5"]
            txt = "$E_{5,5}, L_{5,5}$\n(Cha–Lee!)"
            tcol = "white"
            fw = "bold"
        else:
            col = colors["open"]
            txt = ""
            tcol = "#888888"
            fw = "normal"

        rect = patches.Rectangle((n - 0.48, m - 0.48), 0.96, 0.96,
                                 facecolor=col, edgecolor="#666666", linewidth=0.6)
        ax.add_patch(rect)
        if txt:
            ax.text(n, m, txt, ha="center", va="center", fontsize=7.0, color=tcol, fontweight=fw)

# Draw diagonal staircase boundary n + m <= 10!
xs = []
ys = []
for k in range(1, 10):
    xs.extend([k - 0.5, k + 0.5])
    ys.extend([10 - k + 0.5, 10 - k + 0.5])
ax.plot(xs, ys, color="#111827", linewidth=2.4, linestyle="-", zorder=5,
        label="Complete all-$d$ resolution boundary: $n+m \\leq 10$ (45/45 pairs)")

# Also draw Hagele (Oct 2026) d <= 3 boundary n + m <= 7!
xs7, ys7 = [], []
for k in range(1, 7):
    xs7.extend([k - 0.5, k + 0.5])
    ys7.extend([7 - k + 0.5, 7 - k + 0.5])
ax.plot(xs7, ys7, color="#1D4ED8", linewidth=1.8, linestyle="--", zorder=5,
        label="Hägele (Oct 2026) frontier: $n+m \\leq 7$ ($d \\leq 3$ only)")

ax.set_xlim(0.45, 9.55)
ax.set_ylim(0.45, 9.55)
ax.set_xticks(range(1, 10))
ax.set_yticks(range(1, 10))
ax.set_xlabel("Exponent $n$ (number of letters $A$)")
ax.set_ylabel("Exponent $m$ (number of letters $B$)")
ax.set_title("All-Dimension ($d \\geq 1$) Status of Open Quantum Problem #40 ($L_{n,m}$) and $E_{n,m}$")

legend_handles = [
    patches.Patch(facecolor=colors["c43_m5"], edgecolor="#444", label="This work: $m=5$ Schur-slice ($E_{5,5}\\!\\Rightarrow\\!L_{5,5}$, $E_{1,5}$, $E_{2,5}$; $B\\geq 0$)"),
    patches.Patch(facecolor=colors["c43_m4"], edgecolor="#444", label="This work: $m=4$ SOS ($E_{5,4}, E_{6,4}\\!\\Rightarrow\\!L_{4,5}, L_{4,6}$; ALL $B=B^*$)"),
    patches.Patch(facecolor=colors["c42"],    edgecolor="#444", label="Companion Cycle 42 ($m=3$, $n\\leq 9,12,15,18$; all $d\\geq 1$)"),
    patches.Patch(facecolor=colors["c39"],    edgecolor="#444", label="Companion Cycle 39 ($E_{4,4}$; all $d\\geq 1$, all $B=B^*$)"),
    patches.Patch(facecolor=colors["hagele"], edgecolor="#444", label="Prior literature: $\\min(n,m)\\leq 2$ (all $d\\geq 1$)"),
    plt.Line2D([0], [0], color="#111827", lw=2.4, label="Boundary $n+m=10$: 45/45 pairs proved for all $d\\geq 1$"),
    plt.Line2D([0], [0], color="#1D4ED8", lw=1.8, ls="--", label="Prior frontier $n+m=7$ ($d\\leq 3$, Hägele Oct 2026)"),
]
ax.legend(handles=legend_handles, loc="upper right", frameon=True, framealpha=0.96, fontsize=7.3)
ax.set_aspect("equal")
plt.tight_layout()
plt.savefig("paper/fig_oqp40_grid.pdf", bbox_inches="tight")
plt.close()

# ==================== FIGURE 2: (a) PENTAGON vs COMPLETE GRAPH OBSTRUCTION; (b) COMMUTATOR STABILITY ====================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), gridspec_kw={"width_ratios": [1.0, 1.15]})

# Panel (a): Pentagon with anchor k = i5 at top, left arm (i1, i2), right arm (i4, i3)
angles = np.deg2rad([90, 162, 234, 306, 18])  # i5(top), i1(UL), i2(LL), i3(LR), i4(UR)
pts = np.column_stack([np.cos(angles), np.sin(angles)])
labels_v = ["$i_5 = k$\n(anchor $z$)", "$i_1$ ($x_1$)", "$i_2$ ($x_2$)", "$i_3$ ($x_3$)", "$i_4$ ($x_4$)"]
offsets  = [(0, 0.22), (-0.34, 0.08), (-0.28, -0.18), (0.28, -0.18), (0.34, 0.08)]

# Draw pentagon cycle edges (P_cyc)
for a, b in [(0,1),(1,2),(2,3),(3,4),(4,0)]:
    ax1.plot([pts[a,0], pts[b,0]], [pts[a,1], pts[b,1]], color="#4B5563", lw=2.0, zorder=2)

# Draw arm diagonals (x2+z), (x3+z) in dashed blue (arm denominators)
for a, b in [(0,2),(0,3)]:
    ax1.plot([pts[a,0], pts[b,0]], [pts[a,1], pts[b,1]], color="#2563EB", lw=1.5, ls="--", zorder=2)

# Draw the TWO critical cross-arm Cauchy chords (x1+x4)^{-1} and (x2+x3)^{-1} in bold red!
# Wait: (i2, i3) is already a pentagon edge; the missing Cauchy chord is (i1, i4)!
# Plus cross-arm diagonals (i1, i3) and (i2, i4) in orange dotted (part of P_all!)
ax1.plot([pts[1,0], pts[4,0]], [pts[1,1], pts[4,1]], color="#DC2626", lw=2.8, zorder=3,
         label="Missing Cauchy chord $(x_1+x_4)^{-1}$")
ax1.plot([pts[2,0], pts[3,0]], [pts[2,1], pts[3,1]], color="#DC2626", lw=2.8, zorder=3,
         label="Bottom Cauchy edge $(x_2+x_3)^{-1}$")
for a, b in [(1,3),(2,4)]:
    ax1.plot([pts[a,0], pts[b,0]], [pts[a,1], pts[b,1]], color="#D97706", lw=1.3, ls=":", zorder=2)

# Plot vertices
for idx in range(5):
    fc = "#111827" if idx == 0 else ("#2563EB" if idx in (1,2) else "#059669")
    ax1.scatter(pts[idx,0], pts[idx,1], s=95, color=fc, zorder=4)
    ax1.text(pts[idx,0] + offsets[idx][0], pts[idx,1] + offsets[idx][1], labels_v[idx],
             ha="center", va="center", fontsize=8.5, fontweight="bold" if idx == 0 else "normal")

ax1.text(-0.98, -0.52, "Left arm\n$(x_1, x_2)$", color="#1D4ED8", fontsize=8.3, ha="center", fontweight="bold")
ax1.text( 0.98, -0.52, "Right arm\n$(x_4, x_3)$", color="#047857", fontsize=8.3, ha="center", fontweight="bold")
ax1.text(0.0, -1.24, "$P_{\\mathrm{cyc}}$ infeasible (Farkas $y^\\top b = -15150, -696 < 0$)\n$P_{\\mathrm{all}}$ (complete $K_5$) seals double Cauchy $(x_1+x_4)^{-1}(x_2+x_3)^{-1}$",
         ha="center", va="top", fontsize=7.6, bbox=dict(boxstyle="round,pad=0.35", facecolor="#FEF2F2", edgecolor="#DC2626", lw=0.8))

ax1.set_xlim(-1.45, 1.45)
ax1.set_ylim(-1.62, 1.42)
ax1.axis("off")
ax1.set_title("(a) $m=5$ Schur-Slice & Complete-Graph $K_5$ Denominator")

# Panel (b): Empirical validation of exact commutator bounds on 200 random complex indefinite Hermitian B=B*!
rng = np.random.default_rng(202612)

def direct_An4_np(a_vals, B, n):
    d = len(a_vals)
    A = np.diag(a_vals.astype(complex))
    dp = [[None]*5 for _ in range(n+1)]
    dp[0][0] = np.eye(d, dtype=complex)
    for na in range(n+1):
        for nb in range(5):
            if na==0 and nb==0: continue
            M = np.zeros((d,d), dtype=complex)
            if na > 0: M += dp[na-1][nb] @ A
            if nb > 0: M += dp[na][nb-1] @ B
            dp[na][nb] = M
    A_frac = np.diag((a_vals ** (n / 4.0)).astype(complex))
    AB = A_frac @ B
    AB4 = np.trace(AB @ AB @ AB @ AB).real
    return np.trace(dp[n][4]).real / comb(n + 4, 4) - AB4

for n_val, c_exact, col, mk, lbl in [
    (6, 1.0 / 63.0, "#2563EB", "o", "$E_{6,4}$ ($c = 1/63$, $B=B^*$ indef.)"),
    (5, 1491143.0 / 30034032.0, "#DC2626", "^", "$E_{5,4}$ ($c > 1/21$, $B=B^*$ indef.)"),
]:
    xs_lb, ys_ex = [], []
    for t in range(120):
        d = int(rng.choice([3, 4, 5]))
        # Vary spectral spread and off-diagonal scale so points span 6+ decades!
        spread = 10.0 ** rng.uniform(-1.5, 0.3)
        a = 1.0 + spread * rng.uniform(0.0, 1.0, size=d)
        G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        H = 0.5 * (G + G.conj().T)
        H -= (np.trace(H).real / d) * np.eye(d) # strictly indefinite trace-0 Hermitian!
        # Scale off-diagonal slightly on some samples to probe near-commuting regime
        eps_off = 10.0 ** rng.uniform(-1.2, 0.0)
        B = np.diag(np.diag(H)) + eps_off * (H - np.diag(np.diag(H)))
        ex = direct_An4_np(a, B, n_val)
        row_s = np.sum(((a[None, :] - a[:, None])**2) * (np.abs(B)**2), axis=1)
        lb = c_exact * np.sum((a ** (n_val - 4)) * (row_s ** 2))
        assert ex >= lb * (1.0 - 1e-10), f"Violation at n={n_val}: {ex} < {lb}"
        xs_lb.append(lb)
        ys_ex.append(ex)
    ax2.scatter(xs_lb, ys_ex, s=16, alpha=0.72, color=col, marker=mk, edgecolors="none", label=lbl)

lims = [1e-10, 1e4]
ax2.plot(lims, lims, "k--", lw=1.3, label="Equality line (excess = lower bound)")
ax2.set_xscale("log")
ax2.set_yscale("log")
ax2.set_xlim(1e-9, 1e3)
ax2.set_ylim(1e-9, 1e4)
ax2.set_xlabel("Certified row-sum lower bound $c_{n,4}\\sum_i a_i^{n-4}(\\sum_j (a_j-a_i)^2|B_{ij}|^2)^2$")
ax2.set_ylabel("Exact trace excess $A_{n,4}(A, B) - \\mathrm{Tr}((A^{n/4}B)^4)$")
ax2.set_title("(b) Certified Indefinite-Hermitian Stability ($d\\in\\{3,4,5\\}$)")
ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.6)
ax2.grid(True, which="major", ls=":", alpha=0.5)

plt.tight_layout()
plt.savefig("paper/fig_schur_slice_and_stability.pdf", bbox_inches="tight")
plt.close()
print("Saved paper/fig_oqp40_grid.pdf and paper/fig_schur_slice_and_stability.pdf successfully!")
