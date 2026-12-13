"""Two-stage reduced-space multistart search with 10 micrometers of stroke margin.
The variable x consists of translation, rotation vector and peak force / 500.
B and T contain local anchors, U contains nominal leg directions.
Use printed=True for the M17 right side.
"""
import numpy as np
from scipy.spatial.transform import Rotation
from scipy.optimize import minimize
B = np.array([[0.150037, 0.150037, -0.040202, -0.109834, -0.109834, -0.040202], [-0.040202, 0.040202, 0.150037, 0.109834, -0.109834, -0.150037], [0.016637] * 6]).T
T = np.array([[0.109834, 0.109834, 0.040202, -0.150037, -0.150037, 0.040202], [-0.109834, 0.109834, 0.150037, 0.040202, -0.040202, -0.150037], [-0.016637] * 6]).T
rot = lambda x: Rotation.from_rotvec(x).as_matrix()
O = rot([0, 0, np.pi / 6])
B = np.array([B, B @ O.T])
T = np.array([T, T @ O.T])
U = T - B + [0, 0, 0.5069351]
U /= np.linalg.norm(U, axis=2, keepdims=True)

def model(x, m=0, printed=False, debug=False):
    p = np.array([[0, 0, 0], x[:3], [0, 0, 0.65]])
    R = np.array([np.eye(3), rot(x[3:6]), np.eye(3)])
    b = B @ R[:-1].transpose(0, 2, 1) + p[:-1, None]
    t = T @ R[1:].transpose(0, 2, 1) + p[1:, None]
    l = t - b
    d = np.linalg.norm(l, axis=2)
    u = l / d[:, :, None]
    local = u @ R[:-1]
    top = u @ R[1:]
    c = np.cos(np.deg2rad(55))
    g = [d - 0.38045, 0.580434 - d, (U * local).sum(2) - c, (U * top).sum(2) - c, local[:, :, 2], R[1].diagonal() - 0.5]
    A = np.concatenate([np.cross(b, u), u], axis=2).transpose(0, 2, 1)
    mass = 7.235 + m
    h = 14.47 * p[1] + (0.2 * (b[1] + 0.089 * u[1]) + 0.15 * (t[1] - 0.05 * u[1])).sum(0)
    W = np.array([[-h[1], h[0], 0, 0, 0, -(mass + 14.47 + 2.1)], [0, 0, 0, 0, 0, -mass]]) * 9.81
    if printed:
        W[1, :3] = (W[1, :3] - np.cross(p[1], W[1, 3:])) @ R[1]
        W[1, 3:] = W[1, 3:] @ R[1]
    f = np.linalg.solve(A, W[:, :, None])[:, :, 0]
    if debug:
        return (d, f, np.linalg.cond(A), min((np.min(a) for a in g)))
    return np.hstack([a.flatten() for a in g + [x[6] - f / 500, x[6] + f / 500]])
if __name__ == '__main__':
    rng = np.random.default_rng(23)
    for m, pr in [(0, False), (5, False)]:
        best = 1000000.0
        for k in range(24):
            a = k * np.pi / 12
            x = np.r_[0.24 * np.cos(a), 0.24 * np.sin(a), 0.325, rng.normal(0, 0.3, 3), 1.5]
            r = minimize(lambda x: x[-1], x, method='SLSQP', constraints={'type': 'ineq', 'fun': lambda x: model(x, m, pr)}, options=dict(ftol=1e-10, maxiter=150))
            if model(r.x, m, pr).min() > -1e-07 and r.fun < best:
                best = r.fun
                print(m, pr, k, 500 * best, r.x.tolist(), model(r.x, m, pr, True), flush=True)
