"""
Generate 3 publication-grade 300-DPI figures for Paper 100:
  fig1_linear_vs_quadratic_window.png   — Theorem A: Collapse of grh-lean [t, t^2] to [t, lambda*t]
  fig2_variational_phase_boundary.png   — Theorem B: Exact Phase Boundary lambda_crit = max(1, (alpha+gamma)/delta0)
  fig3_grh_lean_scale_exponents.png     — Theorem C: star_inequality, primeError exponent, and New.grh divisor LP
"""
from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


OUT_DIR = Path(__file__).resolve().parent.parent.joinpath("paper", "figures")
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def solve_rho(sigma: float, s_tot: float = 2.0) -> float:
    lo, hi = sigma + 1e-12, sigma + 20.0 + 10.0 * math.sqrt((1.0 + s_tot) * sigma)
    while hi * math.log(hi / sigma) - (hi - sigma + 1.0 + s_tot) < 0:
        hi *= 2.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if mid * math.log(mid / sigma) - (mid - sigma + 1.0 + s_tot) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_beta_lam(sigma: float, s_tot: float, kappa: float) -> tuple[float, float]:
    lo, hi = 1e-12, sigma - 1.0 - 1e-12
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if mid * (s_tot + kappa * math.log(sigma / mid)) - kappa * (sigma - 1.0 - mid) < 0:
            lo = mid
        else:
            hi = mid
    b = 0.5 * (lo + hi)
    return b, kappa / b


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=300)

    # Panel A: Upper window endpoint V(t) vs t (log-log): grh-lean t^2 vs our linear windows
    t_vals = np.logspace(1, 8, 200)
    ax1.loglog(t_vals, t_vals ** 2, "-", color="#c0392b", lw=2.2, label=r"grh-lean quadratic: $V(t) = t^2$")
    ax1.loglog(t_vals, 678.0 * t_vals, "--", color="#e67e22", lw=1.9, label=r"Ours ($\sigma=3, R=3.01$): $678\,t$")
    ax1.loglog(t_vals, 16.6 * t_vals, "-.", color="#2980b9", lw=2.0, label=r"Ours ($\sigma=3, R=3.50$): $16.6\,t$")
    ax1.loglog(t_vals, 4.35 * t_vals, "-", color="#27ae60", lw=2.2, label=r"Ours ($\sigma=1000, \delta_0=1/2$): $4.35\,t$")
    ax1.loglog(t_vals, t_vals, ":", color="#7f8c8d", lw=1.3, label=r"Lower endpoint $u = t$")

    ax1.annotate(
        r"$6\times 10^5\times$ shorter at" + "\n" + r"$t = 10^7$ ($\log x = 10$)",
        xy=(1e7, 16.6e7), xytext=(5e3, 3e2),
        arrowprops=dict(arrowstyle="->", color="#2980b9", lw=1.3, connectionstyle="arc3,rad=0.14"),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#2980b9", alpha=0.95),
        fontsize=8.3, color="#2980b9", fontweight="bold",
    )
    ax1.set_xlim(1e1, 1e8)
    ax1.set_ylim(1e1, 1e16)
    ax1.set_xlabel(r"Window start $t$ ($t = 10^6 \log x$ in Main.lean)")
    ax1.set_ylabel(r"Window upper endpoint $V(t)$ ($\log x_1 \leq V(t)$)")
    ax1.set_title("(a) Quadratic-to-Linear Window Collapse")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.8)

    # Panel B: Optimal linear slope lambda*(sigma) vs shift sigma for delta0 = 0.01, 0.1, 0.5, 2.0
    sigmas = np.logspace(np.log10(2.2), np.log10(2000.0), 120)
    configs = [
        (0.10, "#c0392b", r"$\delta_0 = 0.10$ (sharp LB $= 20$)"),
        (0.50, "#2980b9", r"$\delta_0 = 0.50$ (GRH strip, LB $= 4$)"),
        (1.00, "#8e44ad", r"$\delta_0 = 1.00$ (sharp LB $= 2$)"),
        (2.00, "#27ae60", r"$\delta_0 = 2.00$ (sharp LB $= 1$)"),
    ]
    for d0, col, lbl in configs:
        lams = []
        for s in sigmas:
            km = 2.0 / math.log(1.0 + d0 / s)
            k = max(km, solve_rho(s, 2.0))
            _, lm = solve_beta_lam(s, 2.0, k)
            lams.append(lm)
        ax2.loglog(sigmas, lams, "-", color=col, lw=2.0, label=lbl)
        ax2.axhline(max(1.0, 2.0 / d0), color=col, ls=":", lw=1.1, alpha=0.75)

    ax2.axvline(3.0, color="#7f8c8d", ls="--", lw=1.2)
    ax2.text(3.25, 1.35, r"$\sigma=3$" + "\n(grh-lean)", fontsize=8.0, color="#555555")
    ax2.set_xlim(2.2, 2000)
    ax2.set_ylim(0.85, 120)
    ax2.set_xlabel(r"Laplace shift parameter $\sigma > 1$ (radius $R \uparrow \sigma+\delta_0$)")
    ax2.set_ylabel(r"Optimal linear window ratio $\lambda^*(\sigma, \delta_0)$")
    ax2.set_title(r"(b) Convergence to Sharp Limit $\max(1, 2/\delta_0)$ as $\sigma \to \infty$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig1_linear_vs_quadratic_window.png"), dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=300)

    # Panel A: Phase diagram in (delta0, lambda) space for alpha=gamma=1
    d0s = np.logspace(-2, np.log10(4.0), 250)
    lam_crit = np.maximum(1.0, 2.0 / d0s)
    lam_sig3 = []
    lam_sig100 = []
    rho3 = solve_rho(3.0, 2.0)
    rho100 = solve_rho(100.0, 2.0)
    for d0 in d0s:
        _, l3 = solve_beta_lam(3.0, 2.0, max(2.0 / math.log(1.0 + d0 / 3.0), rho3))
        _, l100 = solve_beta_lam(100.0, 2.0, max(2.0 / math.log(1.0 + d0 / 100.0), rho100))
        lam_sig3.append(l3)
        lam_sig100.append(l100)

    ax1.loglog(d0s, lam_sig3, "--", color="#e67e22", lw=1.8, label=r"Achievable at fixed $\sigma = 3$")
    ax1.loglog(d0s, lam_sig100, "-.", color="#2980b9", lw=1.9, label=r"Achievable at $\sigma = 100$")
    ax1.loglog(d0s, lam_crit, "-", color="#2c3e50", lw=2.3, label=r"Exact phase boundary $\lambda_{\mathrm{crit}} = \max(1, 2/\delta_0)$")
    ax1.fill_between(d0s, 0.5, lam_crit, color="#c0392b", alpha=0.12, label=r"Impossible ($E\equiv 0, E'=-e^{-\delta_0 v}$)")
    ax1.fill_between(d0s, lam_crit, 1500, color="#27ae60", alpha=0.07, label=r"Achievable ($\sigma \to \infty$)")

    ax1.plot([0.5], [4.0], "ko", ms=6)
    ax1.annotate(r"GRH strip ($\delta_0=1/2, \lambda_{\mathrm{crit}}=4$)", xy=(0.5, 4.0), xytext=(0.04, 1.3),
                 arrowprops=dict(arrowstyle="->", color="black", lw=1.1), fontsize=8.0, fontweight="bold")
    ax1.set_xlim(0.01, 4.0)
    ax1.set_ylim(0.7, 1200)
    ax1.set_xlabel(r"Analyticity strip width $\delta_0$ ($\mathrm{Re}\,s > 1 - \delta_0$)")
    ax1.set_ylabel(r"Linear window ratio $\lambda$ ($u \in [t, \lambda t]$)")
    ax1.set_title("(a) Exact Two-Parameter Phase Boundary")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.5)

    # Panel B: Variational unimodality at sigma=3, S=2: left f(rho) (min = 3e) & right C(beta) (min = 1/beta*)
    rhos = np.linspace(3.5, 18.0, 250)
    f_rho = rhos / np.log(rhos / 3.0)
    ax2.plot(rhos, f_rho, "-", color="#2980b9", lw=2.2, label=r"Left slope $f(\rho) = \rho / \ln(\rho/3)$")
    ax2.plot([3 * math.e], [3 * math.e], "ro", ms=6.5, zorder=5, label=r"Exact minimum $\rho^* = f(\rho^*) = 3e \approx 8.155$")
    ax2.axhline(3 * math.e, color="#c0392b", ls=":", lw=1.2)
    ax2.annotate(r"$\rho^* = 3e \approx 8.155$", xy=(3 * math.e, 3 * math.e), xytext=(11.2, 6.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.2, connectionstyle="arc3,rad=-0.12"),
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.92),
                 fontsize=8.8, color="#c0392b", fontweight="bold")
    ax2.set_xlim(3.5, 18.0)
    ax2.set_ylim(6.0, 22.0)
    ax2.set_xlabel(r"Free left-barrier decay exponent $\rho > \sigma = 3$")
    ax2.set_ylabel(r"Required moment slope $\kappa_{\mathrm{left}}(\rho)$")
    ax2.set_title(r"(b) Exact Left-Barrier Saddle at $\sigma = 3$ ($\rho^* = 3e$)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=8.2)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig2_variational_phase_boundary.png"), dpi=300)
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=300)

    # Panel A: star_inequality bound ratio (grh-lean logB^2*B vs our 25*logB*B) and primeError exponent vs eps
    eps_vals = np.linspace(0.0005, 0.01, 200)
    grh_exp = 8.0 * eps_vals - 0.5
    our_exp_6 = 6.0 * eps_vals - 0.5
    our_exp_5 = 5.01 * eps_vals - 0.5

    ax1.plot(eps_vals * 100, grh_exp, "-", color="#c0392b", lw=2.1, label=r"grh-lean Main.lean: $8\varepsilon - 1/2$")
    ax1.plot(eps_vals * 100, our_exp_6, "--", color="#e67e22", lw=1.9, label=r"Tightened without $\delta$: $6\varepsilon - 1/2$")
    ax1.plot(eps_vals * 100, our_exp_5, "-", color="#27ae60", lw=2.2, label=r"Ours via $25(\log b)\mathcal{B}$: $5.01\varepsilon - 1/2$")
    ax1.fill_between(eps_vals * 100, our_exp_5, grh_exp, color="#27ae60", alpha=0.12, label=r"Recovered exponent margin $\approx 3\varepsilon$")
    ax1.set_xlim(0.05, 1.0)
    ax1.set_ylim(-0.505, -0.405)
    ax1.set_xlabel(r"Scale parameter $100\,\varepsilon$ ($\varepsilon < 1/100$ in AdmissibleData.lean)")
    ax1.set_ylabel(r"Prime-error exponent $\beta - 1$ ($R_{N_0}(x) \leq x^{\beta-1}$)")
    ax1.set_title("a) Sharpening of eventually_primeError_le_rpow")
    ax1.set_title("(a) Sharpening of eventually_primeError_le_rpow", fontsize=10.2)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.8)

    # Panel B: Exact New.grh divisor LP D*(M, c) = max(floor(M/2)+1, c+1) vs scale constant M
    m_vals = np.arange(4, 105, 2)
    d_c8 = np.maximum(m_vals // 2 + 1, 9)
    d_c6 = np.maximum(m_vals // 2 + 1, 7)

    ax2.plot(m_vals, d_c8, "--", color="#c0392b", lw=2.0, label=r"$c_{\mathrm{rem}} = 8$ (grh-lean): $\max(\lfloor M/2\rfloor+1, 9)$")
    ax2.plot(m_vals, d_c6, "-", color="#2980b9", lw=2.2, label=r"$c_{\mathrm{rem}} = 6$ (ours): $\max(\lfloor M/2\rfloor+1, 7)$")
    ax2.plot([100], [51], "ro", ms=6.5, zorder=5)
    ax2.annotate(r"Main.lean: $M=100 \Rightarrow D^*=51$" + "\n(scale-bottlenecked!)",
                 xy=(100, 51), xytext=(32, 41),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.2, connectionstyle="arc3,rad=-0.08"),
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#c0392b", alpha=0.96),
                 fontsize=8.0, color="#c0392b", fontweight="bold")
    ax2.axvline(14, color="#7f8c8d", ls=":", lw=1.2)
    ax2.annotate(r"Prime-error regime ($M < 14$)",
                 xy=(10.5, 8.2), xytext=(30, 8.0),
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#aaaaaa", alpha=0.95),
                 fontsize=7.8, color="#444444")
    ax2.set_xlim(4, 106)
    ax2.set_ylim(4, 62)
    ax2.set_xlabel(r"Scale constant $M$ in $M\log\log b \leq \log x$")
    ax2.set_ylabel(r"Minimal integer divisor $D^*(M, c_{\mathrm{rem}})$ in New.grh")
    ax2.set_title("(b) Exact LP Bottleneck of Divisor 51 in New.grh", fontsize=10.2)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig3_grh_lean_scale_exponents.png"), dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures cleanly in", OUT_DIR)
