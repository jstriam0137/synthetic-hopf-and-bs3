"""Reproduce the classical circle-Hopf illustration, independently of proof code.

Run from any directory with Python, NumPy and Matplotlib installed.
The PDF is a vector figure; the PNG is for visual review.
Coordinates and the convention for the Hopf map are explained in Appendix E.
"""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.patches import FancyArrowPatch
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Serif", "font.size": 9,
    "mathtext.fontset": "dejavuserif", "pdf.fonttype": 42,
    "savefig.facecolor": "white",
})

# h(z1,z2)=(2 Re(z1 conjugate(z2)),2 Im(z1 conjugate(z2)),|z1|²-|z2|²).
# The common phase t traces one complete fibre.  Projection is from
# (0,0,0,1) in R4 with coordinates (Re z1, Im z1, Re z2, Im z2).
theta = np.pi / 2
phases = [np.pi / 6, 5 * np.pi / 6, 3 * np.pi / 2]
colours = ["#005AB5", "#D87900", "#A72C76"]
t = np.linspace(0, 2 * np.pi, 360, endpoint=False)
u = np.linspace(0, 2 * np.pi, 9, endpoint=False)
faces, face_colours = [], []
base_points = []

for phi, colour in zip(phases, colours):
    z1 = np.cos(theta / 2) * np.exp(1j * t)
    z2 = np.sin(theta / 2) * np.exp(1j * (t - phi))
    h = np.column_stack((2 * (z1 * z2.conj()).real,
                         2 * (z1 * z2.conj()).imag,
                         abs(z1) ** 2 - abs(z2) ** 2))
    expected = np.array([np.sin(theta) * np.cos(phi),
                         np.sin(theta) * np.sin(phi), np.cos(theta)])
    assert np.max(abs(abs(z1) ** 2 + abs(z2) ** 2 - 1)) < 2e-14
    assert np.max(abs(h - expected)) < 2e-14
    curve = np.column_stack((z1.real, z1.imag, z2.real)) / (1 - z2.imag[:, None])
    base_points.append(expected)

    # Give the plotted centreline a small round visual thickness.  Its image
    # is a Euclidean circle, so the centre/radial frame is recovered by SVD
    # and a least-squares circle equation (not by assuming uniform speed).
    origin = curve.mean(axis=0)
    _, _, vt = np.linalg.svd(curve - origin, full_matrices=False)
    plane = vt[:2]
    xy = (curve - origin) @ plane.T
    fit = np.linalg.lstsq(np.column_stack((2 * xy, np.ones(len(xy)))),
                         (xy ** 2).sum(axis=1), rcond=None)[0]
    centre = origin + fit[:2] @ plane
    radial = curve - centre
    radii = np.linalg.norm(radial, axis=1)
    assert np.ptp(radii) < 1e-12
    radial /= radii[:, None]
    normal = np.cross(plane[0], plane[1])
    frame = np.cos(u)[None, :, None] * radial[:, None, :] + np.sin(u)[None, :, None] * normal
    tube = curve[:, None, :] + 0.027 * frame
    light = np.array([-0.45, -0.3, 0.84]); light /= np.linalg.norm(light)
    rgb = np.array(to_rgb(colour))
    for j in range(len(t)):
        for k in range(len(u)):
            jj, kk = (j + 1) % len(t), (k + 1) % len(u)
            faces.append([tube[j, k], tube[jj, k], tube[jj, kk], tube[j, kk]])
            shade = 0.63 + 0.37 * max(0, float(frame[j, k] @ light))
            face_colours.append(rgb * shade + (1 - shade) * 0.12)

fig = plt.figure(figsize=(8.2, 2.8), layout="constrained")
gs = fig.add_gridspec(1, 2, width_ratios=[1.65, 1])
left = fig.add_subplot(gs[0], projection="3d")
left.add_collection3d(Poly3DCollection(faces, facecolors=face_colours,
                                      edgecolors="none", linewidths=0,
                                      antialiased=False, zsort="average"))
left.set(xlim=(-2.6, 2.6), ylim=(-2.6, 2.6), zlim=(-2.0, 2.0))
left.set_box_aspect((5.2, 5.2, 4.0), zoom=1.60)
left.view_init(elev=23, azim=-57)
left.set_proj_type("ortho")
left.set_axis_off()
left.set_title("Three circle fibres, projected into $\\mathbb{R}^3$", pad=-7)

right = fig.add_subplot(gs[1], projection="3d")
a, b = np.meshgrid(np.linspace(0, 2 * np.pi, 73), np.linspace(0, np.pi, 37))
xx, yy, zz = np.cos(a) * np.sin(b), np.sin(a) * np.sin(b), np.cos(b)
right.plot_wireframe(xx, yy, zz, rstride=6, cstride=9,
                     color="#A7ADB5", linewidth=0.42, alpha=0.55)
for p, colour, label in zip(base_points, colours, ["A", "B", "C"]):
    right.scatter(*p, color=colour, edgecolor="white", linewidth=0.8,
                  s=72, depthshade=False, zorder=10)
    right.text(*(1.19 * p + np.array([0, 0, 0.02])), label,
               color=colour, ha="center", va="center", fontsize=10,
               fontweight="bold")
right.set(xlim=(-1.25, 1.25), ylim=(-1.25, 1.25), zlim=(-1.25, 1.25))
right.set_box_aspect((1, 1, 1), zoom=1.22)
right.view_init(elev=23, azim=-57)
right.set_proj_type("ortho")
right.set_axis_off()
right.set_title("Their three images on $S^2$", pad=-7)
fig.add_artist(FancyArrowPatch((0.545, 0.48), (0.635, 0.48),
                              transform=fig.transFigure, arrowstyle="->",
                              mutation_scale=13, color="#4B5563", linewidth=1.0))
fig.text(0.585, 0.52, "$h$", ha="center", va="bottom", fontsize=10)

fig.savefig(OUT / "classical-hopf-fibres.pdf", bbox_inches="tight", pad_inches=0.04,
            metadata={"Title": "Three classical circle Hopf fibres",
                      "Author": "Reproducible coordinate illustration",
                      "CreationDate": None, "ModDate": None})
fig.savefig(OUT / "classical-hopf-fibres.png", dpi=180, bbox_inches="tight", pad_inches=0.04)
plt.close(fig)
print(OUT / "classical-hopf-fibres.pdf")
