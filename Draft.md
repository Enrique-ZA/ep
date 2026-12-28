---
title: "Derivation of the Standard Model Mass Spectrum from Strands, $\\alpha$, $G$ and the Heat-Kernel Charge Cost"
author: "Enrique Nelson"
email: "enriquenelson@proton.me"
date: "November 2026"
lang: en
documentclass: article
fontsize: 11pt
geometry: margin=1in
---

## Abstract

The dimensionless mass spectrum of elementary particles, $m(N) = m_0\,|N + \delta_{\mathrm{slip}}(N)|$, is specified conditional on four input categories and the structural identifications below: topology (strands, windings and the dimensionless invariants they supply), the fine-structure constant $\alpha$, Newton's constant $G$, and the Yang–Mills heat-kernel charge cost of a centre vortex. The formal verification uses a mesh realization of the dimensionless structure; the mass equations require its invariant data, rather than a physical lattice spacing. This realization supplies the spatial mesh dimension $d=3$, $\mathrm{Lk}=1$, $D=11$, $N_c=10$, $\dim\mathrm{SO}(6)=15$, $N_c^d=1000$. The mass quantum $m_0 = 0.51043$ MeV follows from the heat-kernel charge-cost prescription with a specified correction through second order in $\alpha$; the admissible single-component labels in the specified two-strand family are the odd integers, split into LOCKED and FREE sectors by the Alexander polynomial at the Alexander evaluation phase $e^{2\pi i/10}$; and the prescribed strand equation assigns a mass to each admissible charged knot with the crystal parameters $\xi$, $\varphi_{\mathrm{Zak}}$ (from $\alpha$ and $N_c$) and $\varphi_{\mathrm{geom}}$ (from the WZW level $k=N_c$). The lepton integers $207$ and $3481$ follow from a $\mathbb{Z}_3$-symmetric mass matrix with equal weight on its symmetric and doublet sectors and the prescribed cyclic boundary phase $\varphi=2/9$ rad. Under the neutral-sector postulate, the neutrinos follow from the same strand step: eliminating the two-dimensional heavy block of the neutral sector leaves a rank-2 light matrix, so $m_1=0$ and $m_2/m_3=(\sqrt2-1)^2$ with $m_3=0.0503$ eV, and both mass-squared differences lie inside their $1\sigma$ ranges. Comparison with the 12 measured masses is a separate assignment stage ($\chi^2 = 0.017$ with diagonal covariance, $n = 12$, $k = 0$; $0.11\le\chi^2_{\rm cov}\le0.16$ with the common-mode covariance of $m_0$, with Mahalanobis radius at most $0.40$ under that covariance approximation). The arithmetic BIC proxy is approximately $3.0\times10^6$ under the continuous-parameter convention ($k=0$), and is approximately $143$ when the eight selected integers are counted as effective parameters ($k=8$). These are arithmetic BIC proxies under a diagonal-error convention, not established model evidences; a normalized joint evidence functional, integrating the shared scale and summing allowed assignments for specified probability laws, is derived in §9.3.1.

**Keywords:** particle mass spectrum | knot topology | heat-kernel charge cost | neutrino masses | formal verification

**Correspondence:** (E. Nelson) enriquenelson@proton.me

---

## 1. Introduction

### 1.1 Masses and dimensionless structure

This paper develops a topological mass formula,

$$m(N) = m_0\,\bigl|N + \delta_{\mathrm{slip}}(N)\bigr|$$

for the charged single-knot branch, conditional on the postulates and normalizations stated below. The additive two-constituent and neutral branches have separate rules. Comparison with data is kept apart from the derivation: the derivation uses no particle mass; measured masses enter only in the assignment of integers to particles (§7) and in the statistics (§9).

The Standard Model relates masses to the Higgs vacuum expectation value, gauge couplings, Yukawa couplings and scalar self-coupling. It does not fix the observed Yukawa hierarchy. The present construction does not challenge or replace the Standard Model; indeed, none of this derivation could be formulated or evaluated without its empirical precision. Rather, it investigates a complementary, bottom-up origin for those mass scales: treating continuous wave mechanics as the long-wavelength limit of oscillating strands, and viewing elementary particles in the familiar field-theoretic tradition of topological solitons whose mass ratios are governed by discrete knot invariants rather than continuously tuned Yukawa parameters. The starting point here is different: **dimensionless topological invariants**, with the cited algebraic consequences and specified invariants checked in Lean under their encoded hypotheses; cited analytic results and physical identifications have separate status.

### 1.2 The four inputs

| # | Input | Role | Supplied by |
|---|---|---|---|
| 1 | Topology | Strands, winding numbers and the dimensionless invariants (integers, ratios, $\pi$) | Postulate 1 |
| 2 | $\alpha$ | Electromagnetic coupling: a dimensionless number, not a magnitude | value $1/\alpha = 137.035999084$ |
| 3 | $G$ | Gravitational constant: the only magnitude, it fixes the unit of mass | value $6.67430\times10^{-11}$ in SI |
| 4 | Heat-kernel charge cost | $\sigma_c = C_2(R_{\min},c)/(2\beta)$ for a centre-vortex sector | Derived below (Postulate 3) |

Topological invariants (winding numbers $N = \mathrm{Tw} + \mathrm{Wr}$, linking, Alexander data) come from the strands. $G$ is the only input that carries a unit; every other input is a dimensionless number, and the masses are fixed in that unit. Every result is a dimensionless ratio to the reduced Planck mass $M^*_{\rm Pl}$; for the mass quantum, $m_0/M^*_{\rm Pl}=\tfrac{1000}{15}\,\alpha^{11}f_{\rm rad}$ (§4.1), and $G$ converts the ratio to MeV. The measured masses are not inputs: they enter in §7 (assignment of integers) and §9 (statistics).

> **Formal verification:** the mass function is defined from these inputs alone: [[file:YMEP/Inputs.lean]]; the measured values used in the comparison are listed in [[file:YMEP/PDGInputs.lean]].

### 1.3 Scope

Throughout this manuscript, the **mesh companion** denotes Enrique Nelson, *Dimensionless Invariants and Convergence on a Close-Packed Hexagonal Mesh* (2026), listed in the References. It supplies the mesh realization and invariant readouts. The heat-kernel charge cost is derived here from the diagonal character spectrum.

The physical proposal is that topology supplies strands, windings and the dimensionless structure needed for the mass equations. A mesh is not required as a physical constituent: any realization supplying the same invariant data and operator relations gives the same derivation. The Lean verification presented here was carried out using the mesh realization in the companion paper, *Dimensionless Invariants and Convergence on a Close-Packed Hexagonal Mesh* (Nelson, 2026). Its scale-independent geometric and combinatorial readouts provide a concrete construction of the required data.

In this model, an elementary particle is a stable closed framed knot. Its winding and linking charges are dimensionless topological invariants: they are preserved under continuous deformations that respect the framing and avoid strand crossings. The neighbour-state dimensions and normalized geometric readouts are also dimensionless, but describe the specified realization; their independence of physical scale is distinct from invariance under topological deformation. The same distinction applies to $\alpha$: it can in principle arise from dimensionless topological structure, but its measured value remains Input 2 here. No mesh-independent determination of that value is assumed. Thus topology alone suffices as the structural framework, without requiring a physical mesh, conditional on the invariant and dynamical identifications stated below.

Natural units $\hbar=c=1$ are used in derivations. Restoring $\hbar$ and $c$ converts mass to SI units or MeV; they are unit-conversion constants, not additional fitted mass scales. In this sense $G$ is the only magnitude input. A future dimensionless gravitational relation, for example one determining $\alpha_G(m)=Gm^2/(\hbar c)$ relative to an independently specified reference, could replace this scale-setting input; no such derivation is claimed here.

### 1.4 Chain of the derivation

1. **Dimensionless invariants and their mesh realization** (§3): $d$, $\mathrm{Lk}$, $D$, $N_c$, $\dim\mathrm{SO}(6)$, $N_c^d$ from the mesh.
2. **Mass quantum** (§4): $m_0$ from $G$, $\alpha$, the heat-kernel cost and the mesh integers.
3. **Stable knot spectrum** (§5): odd $N$; LOCKED/FREE by the Alexander polynomial at $\zeta = e^{2\pi i/10}$.
4. **Strand equation** (§6): $m(N)=m_0|N+\delta_{\mathrm{slip}}(N)|$, with all crystal parameters from $\alpha$ and the mesh integers.
5. **Assignment of integers to particles** (§7), **antiparticles** (§8), **statistics** (§9), **ghost masses** (§10).

$$\boxed{\begin{gathered}
\text{topological structure} + \alpha + G + \text{heat-kernel charge cost} \\
\longrightarrow\; m(N) = m_0\,\bigl|N + \delta_{\mathrm{slip}}(N)\bigr| \\
\longrightarrow\; 12/12,\;\; \chi^2 = 0.017,\;\; \text{BIC proxy } \mathrm{BF}_{10} \approx 3.0 \times 10^6\ (k=0)
\end{gathered}}$$

> **Formal verification:** for $(n,k,k_{\mathrm{null}})=(12,0,12)$ and $\chi^2=0.017474$, the arithmetic BIC proxy of §9.2 satisfies $2.959\times10^{6}\le \mathrm{BF}_{10}\le 2.986\times10^{6}$ ([[YMEP.StatsV2.rowA_bf]]). It is not a computed joint model evidence (§9.2).

### 1.5 What does not depend on the postulates

The postulates of §2 give the physical reading of the construction: the vacuum is made of strands, particles are closed framed knots, and mass is the heat-kernel cost of the knot. The mathematics does not depend on that reading. The formal results are theorems about the stated mathematical objects: integers, invariants, spectra and the functions built from them. They are checked by three independent kernels (Appendix A) and hold whatever those objects are taken to describe. Likewise, the mass formula $m(N)=m_0\,|N+\delta_{\mathrm{slip}}(N)|$ is a definite function of the four inputs, and its agreement with the measured masses (§9) is a numerical property of that function.

If a postulate were shown to be physically wrong, for example if elementary particles turned out not to be knotted strands, the theorems and the numerical agreement would stand. What would change is the explanation of why the formula works. The postulates could then be revised, or replaced by another structure that supplies the same invariant data (§1.3). The central result of this paper is therefore the formula itself: a calculation of the elementary-particle masses from four inputs, only one of which carries a unit. To the author's knowledge, no other calculation reproduces these masses from fewer inputs.

---

## 2. Postulates

### Postulate 1: The vacuum is made of topological strands

Topology supplies the dimensionless invariants: integer winding numbers, linking numbers and the integers of §3. A mesh of strands is a realisation that reads them off its geometry; the mesh used is the close-packed hexagonal (AB) lattice of *Dimensionless Invariants and Convergence on a Close-Packed Hexagonal Mesh* (Nelson, 2026), chosen because it contains centre vortices ('t Hooft 1978, ref. 38; Reinhardt–Engelhardt 2004, ref. 39). The reduced Planck normalization in §4.4 supplies the gravitational scale; no string-theory compactification is assumed.

### Postulate 2: Particles are closed framed knots

An elementary particle is a stable closed framed knot with topological charge

$$N = \mathrm{Tw} + \mathrm{Wr} \in \mathbb{Z},$$

the twist plus the writhe of the framed knot (Kauffman 1993). On the AB basal cycle the mesh companion constructs a unit-normal field with $\mathrm{Tw}=n$, $\mathrm{Wr}=0$ for every integer $n$, with signed disk linking $n$ and complement winding $n$.

> **Lean verified (mesh):** [[mesh:MeshHexWinding.mesh_dimensionless_with_winding]], [[mesh:MeshDiskLinking.physicalLinking_eq]], [[mesh:MeshFramedCycle.framed_charge_neg]].

### Postulate 3: Mass is the heat-kernel cost of the knot

$$m = m_0 \cdot |N + \delta_{\mathrm{slip}}|,$$

where $m_0$ is the mass quantum of one unit of effective winding and $\delta_{\mathrm{slip}}$ is the phase-slip correction derived in §6. The heat-kernel sector cost used in this prescription follows directly from the character expansion, as follows.

**Diagonal heat-kernel sector cost.** Let $G$ be compact simple, $\beta>0$, and normalize Haar measure to one. Use the Casimir convention $C_2(R)=\langle\lambda,\lambda+2\rho\rangle$ with long-root length squared two. The heat-kernel (Villain) weight is (Chevyrev et al. 2024)
$$w_\beta(U)=\sum_R d_R\chi_R(U)\,e^{-C_2(R)/(2\beta)}.$$
Convolution $T_\beta f(U)=\int_Gw_\beta(UV^{-1})f(V)\,dV$ and matrix-coefficient orthogonality give
$$T_\beta R_{ij}=\lambda_R R_{ij},\qquad \lambda_R=e^{-C_2(R)/(2\beta)}.$$
The factor $d_R$ in the kernel cancels the $1/d_R$ from orthogonality; it is not an extra eigenvalue factor. The trivial representation has $C_2=0$ and $\lambda_{\rm vac}=1$. Restrict to representations of a fixed nonzero centre charge $c$, and let $R_{\min,c}$ attain the smallest Casimir in that sector. Since the exponential decreases with $C_2$,
$$r_c=\frac{\max_{R:\,q(R)=c}\lambda_R}{\lambda_{\rm vac}}
=e^{-C_2(R_{\min},c)/(2\beta)},\qquad
\boxed{\sigma_c=-\log r_c=\frac{C_2(R_{\min},c)}{2\beta}>0}.$$
Here $q(R)$ is the central character. A nonzero charge excludes the trivial representation, so its minimal Casimir is positive. For $\mathrm{SU}(2)$, $\lambda=m\omega$ gives $C_2=m(m+2)/2$ and centre charge $m\bmod2$; the least charged value is $m=1$, hence $C_2=3/2$. The cost $\sigma_c$ is dimensionless per diagonal transfer step. This calculation supplies the diagonal sector input used here; the factorized product prescription is specified in §4.2.

**Linking form and the energy bound.** A framed decomposition with flux weights $f_i$ and linking matrix $L_{ij}$ has the bilinear invariant $\mathcal H=\sum_{i,j}L_{ij}f_if_j$. If every framed linking entry is $N$, the contraction gives
$$\mathcal H=N\Big(\sum_i f_i\Big)^2=\Phi^2N.$$
The common-linking property is the geometric input; the contraction does not assert it for an arbitrary field configuration.

The energy inequality can be derived from a quadratic spectral representation. Let $K$ be a bounded operator representing the linking form on a real inner-product space, so $\mathcal H(b)=\langle Kb,b\rangle$, and set $E(b)=\tfrac12\|b\|^2$. Cauchy–Schwarz gives $|\mathcal H(b)|\le\|K\|\|b\|^2$. In an orthonormal mode representation, with real eigenvalues $\mu_i$ and nonnegative squared amplitudes $w_i$, this becomes
$$\mathcal H=\sum_i\mu_iw_i,\qquad E=\frac12\sum_iw_i,\qquad
|\mu_i|\le\rho\ \Longrightarrow\ E\ge\frac{|\mathcal H|}{2\rho},\quad \rho>0.$$
Thus the coefficient in $E\ge A|\mathcal H|$ is $A=1/(2\rho)$ in this energy normalization. The operator-norm bound holds in a general inner-product space; the explicit mode certificates here are finite sums.

**Saturation, 3D confinement obstruction, and admissible classes.** For $s=\pm1$, the exact excess is
$$2\rho E-s\mathcal H=\sum_i(\rho-s\mu_i)w_i.$$
All terms on the right are nonnegative. Equality requires every occupied mode to have $\mu_i=s\rho$. If a positive extremal mode exists, placing weight $h/\rho$ in it realizes any $h\ge0$ with energy $h/(2\rho)$; a negative extremal mode similarly realizes $h\le0$. In classical 3D magnetohydrodynamics and gauge field theory, this saturation requires an extremal eigenmode of $K$. For magnetic helicity on a domain where $K=\operatorname{curl}^{-1}$ is defined, its eigenvalue $\pm\rho$ corresponds to the Beltrami equation $\nabla\times B=\pm\rho^{-1}B$. The Chae–Constantin (2015) and Nadirashvili (2014) Liouville results rule out nonzero smooth, compactly supported Beltrami fields in $\mathbb R^3$ under their stated hypotheses. They do not construct the bounded inverse-curl operator, its domain, or a fixed-knot spectral decomposition for this model. In the finite spectral class, a two-sided bound $|\mu_i|\le\rho$ and an occupied strictly interior mode $|\mu_i|<\rho$ imply $E>|\mathcal H|/(2\rho)$. A one-sided condition $\mu_i<\rho$ alone establishes only a signed excess: $\mu_i=-\rho$ still saturates the absolute bound. Applying the strict result to a confined flux tube requires the operator and admissibility hypotheses in addition to the cited PDE result.

The 2D framing-phase extension below provides a separate attained variational model without assuming a compactly supported 3D Beltrami field. Instead of requiring a compactly supported 3D Beltrami field in $\mathbb{R}^3$, the extension operates on the auxiliary 2D framing disk $D^2$ along the longitudinal knot loop. On the boundary $S^1$, the single boundary phase mode $e^{iN\theta}$ has the exact monochromatic covariant eigenvalue $q=N+\delta$, whose harmonic extension $r^{|N+\delta|}e^{iN\theta}$ on the punctured disk is single-valued in this periodic gauge and attains the covariant boundary cost $m_0|N+\delta|$.

To obtain the bare strand rule in the unconstrained spectral class, $\mathcal H=\Phi^2N$ and the saturated bare energy give
$$m_{\mathrm{bare}}(N)=\frac{E_{\mathrm{bare}}}{c_{\rm light}^2}=m_0|N|,\qquad
m_0=\frac{\Phi^2}{2\rho c_{\rm light}^2}>0.$$
Here $c_{\rm light}$ is the speed of light. This bare bound applies to the isolated, uncoupled knot ($V_{\mathrm{bind}} = 0$). When the knot interacts with the surrounding lattice mesh and boundary framing connections, on the positive branch the model prescribes $E_{\mathrm{total}}=E_{\mathrm{bare}}+V_{\mathrm{bind}}=m_0c_{\mathrm{light}}^2(N+\delta)$. This equals the calibrated framing boundary cost when that effective-action identification is imposed. For attractive interactions ($V_{\mathrm{bind}} < 0$, as in the up quark with $\delta_{PN}(5) < 0$), the physical rest energy $m(N) = m_0|N+\delta|$ lies strictly below the bare uncoupled threshold $m_0|N|$, saturating the covariant framing bound $\mathcal{E}_\delta[f] \ge |N+\delta|$ rather than the bare unperturbed helicity inequality (§6.1). A common mass quantum requires sector independence of $\Phi^2/\rho$; common $\rho$ and flux magnitude are sufficient. Matching it to §4 requires $\Phi^2/(2\rho c_{\rm light}^2)=m_0$ in the same rest-energy normalization.

> **Formal verification:** [[YMEP.HelicityVar.linking_contraction]], [[YMEP.HelicityVar.quadratic_bound]], [[YMEP.HelicityVar.realizability]], [[YMEP.HelicityVar.energy_bound]], [[YMEP.HelicityVar.excess_identity]], [[YMEP.HelicityVar.saturation_iff]], [[YMEP.HelicityVar.all_helicity_witnesses]], [[YMEP.HelicityVar.witness_is_minimum]], [[YMEP.HelicityVar.mass_bound_from_spectrum]], [[YMEP.HelicityVar.spectral_mass_witness]], [[YMEP.HelicityVar.extra_constraint_gap]], [[YMEP.HelicityVar.extra_constraint_feasible]], [[YMEP.BeltramiObstruction.beltrami_saturates]], [[YMEP.BeltramiObstruction.subextremal_excess]], [[YMEP.BeltramiObstruction.subextremal_strict_bound]], [[YMEP.BeltramiObstruction.multimode_strict_bound]], [[YMEP.BeltramiObstruction.confinement_obstruction]] (signed finite-mode excess), [[YMEP.BeltramiObstruction.absolute_strict_bound]], [[YMEP.BeltramiObstruction.negative_endpoint_saturates]], [[YMEP.BeltramiObstruction.twodim_framing_attained]], [[YMEP.BeltramiObstruction.twodim_mass_attained]], [[YMEP.HelicityCompatibility.no_unshifted_bound_for_up]], [[YMEP.HelicityCompatibility.bound_with_binding]], [[YMEP.HelicityCompatibility.mass_from_binding]]. The rest-energy algebra and normalization are [[YMEP.HelicityMass.mass_eq]], [[YMEP.HelicityMass.integer_mass]], [[YMEP.HelicityMass.massQuantum_pos]], [[YMEP.HelicityMass.coefficient_matching]].

**Loop phase and the corrected index.** A first-order quantum mode on a dimensionless circle has the form $\psi_q(\theta)=e^{iq\theta}$ and obeys $-i\partial_\theta\psi_q=q\psi_q$. The boundary condition $\psi_q(\theta+2\pi)=e^{2\pi i\delta}\psi_q(\theta)$ is equivalent to
$$e^{2\pi iq}=e^{2\pi i\delta}\quad\Longleftrightarrow\quad q=N+\delta,\qquad N\in\mathbb Z.$$
This is the integer-plus-holonomy structure (Barrett–Kerr–Louko 2013). If the positive rest-mass operator has squared dispersion $m^2=m_0^2q^2$, then $m=m_0|N+\delta|$. Quantization fixes the shifted index; it does not prove that dispersion or identify the operator with the strand energy. A single fixed holonomy fixes $\delta$ modulo an integer. Deriving the state-dependent $\delta_{\mathrm{slip}}(N)$ of §6 and its realization in the actual strand dynamics remains a separate task; the extension construction below supplies an explicit compatible boundary operator. Applying the helicity prescription to $\mathcal H_{\rm eff}=\Phi^2(N+\delta)$ is likewise an additional effective-state identification; the topological linking number itself stays integer.

> **Formal verification:** [[YMEP.WindingSpectrum.wave_hasDerivAt]], [[YMEP.WindingSpectrum.wave_monodromy]], [[YMEP.WindingSpectrum.phase_eq_iff]], [[YMEP.WindingSpectrum.boundary_iff]], [[YMEP.WindingSpectrum.mass_of_squared_dispersion]], [[YMEP.WindingSpectrum.strand_mass_from_boundary]], [[YMEP.HelicityMass.corrected_mass]]. The differential identity is checked on the entire complex extension of the circle mode. The domain and self-adjoint spectral realization of the strand operator are not inferred from that identity.

**Framing-phase extension realization.** There is a concrete quadratic boundary action for which the shifted absolute value and its saturating state can both be derived. Choose a reference framing and write the relative framing phase along the knot as $f:S^1\to S^1$ of degree $N$. The parameter $\theta$ runs along the knot. An auxiliary disk fills this phase loop; it is not a transverse spatial cross-section of the strand. The extension is complex valued and may vanish in its interior, so a nonzero boundary degree is admissible.

Let $D_\theta=-i\partial_\theta+\delta$ and use the normalized covariant extension action
$$\mathcal E_\delta[F]=\frac1{2\pi}\int_0^{2\pi}\!\int_0^1\left(r|\partial_rF|^2+\frac{|D_\theta F|^2}{r}\right)dr\,d\theta.$$
In this periodic gauge, the connection is flat on the punctured disk. The equivalent free-derivative gauge is quasiperiodic with boundary multiplier $e^{2\pi i\delta}$; parallel transport for the periodic-gauge connection has the inverse phase. On the boundary mode $f=e^{iN\theta}$, write $F=u(x)e^{iN\theta}$ with $x=-\log r$ and $q=N+\delta$. Then
$$\mathcal E_q[u]=\int_0^\infty(u'^2+q^2u^2)dx
=|q|a^2+\int_0^\infty(u'+|q|u)^2dx,$$
for $u(0)=a$ and vanishing core term $|q|u(x)^2\to0$. The admissible profile $u=a e^{-|q|x}$ attains $\mathcal E_q=|q|a^2$, including the constant profile at $q=0$. Thus the boundary response is $|D_\theta|$, obtained by solving the extension problem rather than assuming a squared mass dispersion (Colbois–Provenzano–Savo 2022, Appendix B.4).

This is also the sharp minimum over all unit-modulus boundary phases of degree $N$, with $\delta$ fixed during the minimization. For traces of finite covariant energy and sufficient regularity for the degree identity, write $f=\sum_k b_ke^{ik\theta}$. Parseval and the Fourier degree identity give $w_k=|b_k|^2\ge0$, $\sum_kw_k=1$ and $\sum_kkw_k=N$ (Hyder–Martinazzi 2025, §2). Hence
$$\mathcal E_\delta[f]=\sum_k|k+\delta|w_k\ge\left|\sum_k(k+\delta)w_k\right|=|N+\delta|.$$
The trace $e^{iN\theta}$ belongs to this fixed-degree class and attains the bound. Its normalized covariant current is $N+\delta$; the framing degree remains $N$.

The harmonic transfer multiplier is $P_q(t)=e^{-t|q|}$. Its logarithmic cost relative to unit bare winding is
$$\frac{-\log P_q(t)}{-\log P_1(t)}=|q|,\qquad t>0.$$
Calibrating that ratio with the independently specified $m_0$ gives $m=m_0|N+\delta|$, with no additional dimensional scale. For $N,N+\delta\ge0$, subtracting the two minimized extension actions gives the binding correction $m_0\delta$. Two separate opposite-winding channels instead have summed cost $2|N|$, consistent with the two-constituent branch.

This establishes attainment and normalization *within the stated framing-phase extension action*. Section 6.1 derives complex scattering modes and a massless two-component kernel action from the pinned strand Hessian, including the moving-frame connection and its kinetic coefficient. It also constructs a nonlinear round-metric completion whose unit sector is the original pinned density and whose attained equivariant sector costs give the same normalized absolute-value rule. Matching the physical base, boundary amplitude and sector-dependent interaction to this disk realization remains part of the effective-action construction. The Fourier/degree correspondence above is a cited analytic result; the countable moment inequality, single-mode witness, radial variational identity and EP phase substitutions are formalized below.

> **Formal verification:** [[YMEP.NormalDisk.energy_excess]], [[YMEP.NormalDisk.attained_minimum]], [[YMEP.NormalDisk.dimensional_mass]], [[YMEP.NormalDisk.relative_cost]], [[YMEP.NormalDisk.mass_from_relative_cost]], [[YMEP.NormalDisk.binding_shift]], [[YMEP.NormalDisk.paired_mass]], [[YMEP.NormalEP.covariant_eigenvalue]], [[YMEP.NormalEP.averaged_current]], [[YMEP.NormalEP.normal_mass_eq_model]], [[YMEP.FramingMinimum.lower_bound]], [[YMEP.FramingMinimum.attained]], [[YMEP.FramingMinimum.minimum_mass]].

**Discrete elimination and subdivision.** The boundary response also has an exact discrete realization. For an interior amplitude $z$, transport its neighboring quantum amplitudes to the same frame, writing them as $v_i$. With nonnegative edge weights $w_i$, let $A=\sum_iw_i>0$, $b=\sum_iw_iv_i$ and $c=\sum_iw_i|v_i|^2$. Eliminating the interior variable gives
$$\sum_iw_i|z-v_i|^2=c-\frac{|b|^2}{A}+A\left|z-\frac bA\right|^2.$$
The minimum is attained at $z=b/A$, and the reduced form remains nonnegative. A common unitary change of frame preserves the reduced cost. The transport replacing an eliminated vertex is $p_{ij}=\bar p_i p_j$; for unit phases, $p_{ij}p_{jk}=p_{ik}$. Thus phase composition is retained during the elimination (Dörfler–Bullo 2013).

For a nonzero covariant index $q$, set $\kappa=|q|$ and $t=e^{-h\kappa}$ for a positive logarithmic slice width $h$. The subdivision-consistent two-endpoint action is
$$C_{\kappa,t}(x,y)=\frac{\kappa}{1-t^2}\big[(1+t^2)(x^2+y^2)-4txy\big].$$
Its exact elimination identity is
$$C_{\kappa,t}(x,y)+\kappa y^2=\kappa x^2+\frac{2\kappa}{1-t^2}(y-tx)^2.$$
For any finite partition, with transfers $t_i$, this telescopes to
$$\sum_{i=0}^{n-1}C_{\kappa,t_i}(u_i,u_{i+1})+\kappa u_n^2
=\kappa u_0^2+\sum_{i=0}^{n-1}\frac{2\kappa}{1-t_i^2}(u_{i+1}-t_iu_i)^2.$$
Every summand on the right is nonnegative. The transported profile $u_{i+1}=t_i u_i$ attains the boundary cost $\kappa u_0^2$ for every partition. Each slice on this profile equals the integral of the previously stated extension density over that slice. At $q=0$, the regular slice action is $(y-x)^2/h$; a constant profile attains zero.

The response is also fixed by elimination itself. The endpoint coefficients $A_t=\kappa(1+t^2)/(1-t^2)$ and $B_t=2\kappa t/(1-t^2)$ obey $A_t^2-B_t^2=q^2$. A nonnegative boundary response satisfying $R=A_t-B_t^2/(A_t+R)$ therefore has $R^2=q^2$, hence $R=|q|$. This is the quadratic refinement fixed point (Bahr–Dittrich–Steinhaus 2011). It supplies a discrete boundary reduction and an attained cost without choosing a slice count or spacing.

Nonlinear terms and admissibility constraints survive the same procedure. If $V(z)$ is an interior potential and $z\in\mathcal D$, the substitution $z=b/A+y$ gives the exact residual $A|y|^2+V(b/A+y)$ with constraint $b/A+y\in\mathcal D$. A boundary-only term is retained additively. Thus the discrete quadratic framing sector is reduced explicitly; the remaining interaction calculation concerns this constrained nonlinear residual and its connection phase. It is not removed by the quadratic identity.

> **Formal verification:** [[YMEP.KronBoundary.star_expansion]], [[YMEP.KronBoundary.star_minimum]], [[YMEP.KronBoundary.star_reduced_nonnegative]], [[YMEP.KronBoundary.reduced_gauge]], [[YMEP.KronBoundary.path_compose]], [[YMEP.KronBoundary.constrained_minimum_iff]], [[YMEP.KronBoundary.recursive_minimum]], [[YMEP.SubdivisionBoundary.cell_completion]], [[YMEP.SubdivisionBoundary.chain_excess]], [[YMEP.SubdivisionBoundary.chain_attained]], [[YMEP.SubdivisionBoundary.chain_lower_bound]], [[YMEP.SubdivisionBoundary.response_from_invariant]], [[YMEP.SubdivisionBoundary.harmonic_framing_cost]], [[YMEP.SubdivisionBoundary.free_cell_minimum]], [[YMEP.SubdivisionBoundary.zero_chain]], [[YMEP.SubdivisionBoundary.cell_eq_slice]].

**Elastic twist and the cycle connection.** The strand's material angle can be measured relative to parallel transport, as in discrete elastic rods (Bergou et al. 2008, ref. 86). Let $d_i$ be its lifted edge increments, $a_i$ the connection increments with the convention $v_i=d_i+a_i$, and $w_i>0$ the local elastic weights. With $\mathcal C=\sum_iw_i^{-1}$ and $\sum_iv_i=Q$, exact elimination gives
$$\sum_iw_iv_i^2=\frac{Q^2}{\mathcal C}+\sum_iw_i\left(v_i-\frac{Q}{\mathcal Cw_i}\right)^2.$$
The increments $v_i=Q/(\mathcal Cw_i)$ have the prescribed sum and attain this minimum. If $\sum_id_i=2\pi N$, then
$$Q=2\pi\left(N+\frac{\sum_i a_i}{2\pi}\right).$$
Opposite changes of material and connection increments preserve $v_i$; a periodic frame change also preserves $\sum_ia_i$. Adding $\sum_iK_i(1-\cos\theta_i)$ retains that nonlinear term exactly in the reduced action. Thus the winding-plus-connection structure follows from elastic transport. At fixed weights, its elastic minimum is quadratic in $Q$; obtaining the framing extension's absolute-value response requires the constrained nonlinear reduction and its normalization in addition to this calculation.

> **Formal verification:** [[YMEP.TwistReduction.completion]], [[YMEP.TwistReduction.lower_bound]], [[YMEP.TwistReduction.relaxed_charge]], [[YMEP.TwistReduction.attained]], [[YMEP.TwistReduction.total_covariant_charge]], [[YMEP.TwistReduction.gauge_invariant]], [[YMEP.TwistReduction.cycle_connection_invariant]], [[YMEP.TwistReduction.pinned_completion]], [[YMEP.TwistReduction.pinned_lower_bound]].

**Boundary transport, induced phase slip, and retained nonlinear residual.**
Converting the reduced Hermitian boundary response $R$ to unitary transport on the boundary gives the Cayley scattering factor (Kottos–Smilansky 2003, Behrndt–Malamud–Neidhardt 2017)
$$U(R,k)=\frac{k-iR}{k+iR}=e^{-2i\arctan(R/k)}.$$
It is exactly unitary, $|U(R,k)|^2=1$, for every positive wavenumber $k>0$. Around a closed knot ribbon loop with $m$ successive crossings, the concatenated unitary transport accumulates the holonomy phase $U^m=e^{-2mi\arctan(R/k)}$. Quantising the closed cycle shifts the effective winding degree by the bare phase slip $\delta_{\rm bare}=-(m/\pi)\arctan(R/k)$. The model realizes a unit-linking ribbon with two crossings ($m=2$), which gives $\delta_{\rm bare}=-(2/\pi)\arctan(R/k)$. Evaluating at the boundary response $R=N_c=10$ and the frozen bare integer wavenumber $k=N$, and including the radiative vertex multiplier $1+\alpha(N_c+\pi)$, gives the prescribed (frozen-phase) Peierls–Nabarro phase slip $\delta_{PN}(N)=-(2/\pi)\arctan(N_c/N)\cdot(1+\alpha(N_c+\pi))$. It is the first iterate of the implicit condition, not its root; §6.2 bounds the difference.

The retained periodic pinning potential $V(y)=K(1-\cos y)$ produces the residual functional $\mathcal R(A,K,y_0,y)=Ay^2+K(1-\cos(y_0+y))$. For positive stiffness $A$ and pinning strength $K$, it is nonnegative and bounded by $Ay^2+2K$; at an unshifted center $y_0=0$, the residual attains its absolute minimum zero at $y=0$. When $2A>K$, its second derivative is at least $2A-K>0$ for every real displacement, so it is strictly convex and coercive and has a unique minimizing displacement. Along the continuous strand profile, the Bogomolny identity $\sqrt{g}v=2\sin(\varphi/2)$ matches kinetic gradient and pinning energy, saturating the BPS bound. The resulting effective winding $q=N+\delta_{\rm slip}(N)$ fixes the boundary response $|q|=|N+\delta_{\rm slip}(N)|$. Calibrated by the universal mass quantum $m_0$, the physical mass is
$$m(N)=m_0\cdot|N+\delta_{\rm slip}(N)|.$$

> **Formal verification:** [[YMEP.BoundaryPhase.cayley_normSq]], [[YMEP.BoundaryPhase.cayley_unitary]], [[YMEP.BoundaryPhase.cayley_re]], [[YMEP.BoundaryPhase.cayley_im]], [[YMEP.BoundaryPhase.cos_two_arctan_ratio]], [[YMEP.BoundaryPhase.sin_two_arctan_ratio]], [[YMEP.BoundaryPhase.cayley_eq_trig]], [[YMEP.BoundaryPhase.cayley_eq_exp]], [[YMEP.BoundaryPhase.cayley_loop_pow]], [[YMEP.BoundaryPhase.bareSlip_two]], [[YMEP.BoundaryPhase.bareSlip_eq_ringSlip]], [[YMEP.BoundaryPhase.dressedSlip_eq_deltaPN]], [[YMEP.BoundaryPhase.framing_mass_eq_model]], [[YMEP.BoundaryPhase.pinningResidual_nonneg]], [[YMEP.BoundaryPhase.pinningResidual_zero_attained]], [[YMEP.BoundaryPhase.pinningResidual_le]], [[YMEP.BoundaryPhase.physical_mass_attained]].


**From cost to the strand equation.** Under Postulate 3, effective signed winding $Q(N)=N+\delta_{\mathrm{slip}}(N)$ carries additive signed cost $S(N)=\sigma_c Q(N)$. Reversing orientation changes its sign, while the mass uses its magnitude. With conversion factor $\kappa=m_0/\sigma_c$,
$$m(N)=\kappa|S(N)|=\frac{m_0}{\sigma_c}\left|\sigma_c\bigl(N+\delta_{\mathrm{slip}}(N)\bigr)\right|
=m_0\left|N+\delta_{\mathrm{slip}}(N)\right|.$$
The additive cost and its conversion to mass are the physical prescription; the character spectrum determines $\sigma_c$. Section 4 fixes $m_0$ using the weight $r_c^D$, with $r_c=\alpha$, and §6 supplies the slip. The breather branch has the separate two-constituent rule stated there.

> **Formal verification:** [[YMEP.SectorCost.sector_weight_max]] (given an attained Casimir minimum), [[YMEP.SectorCost.neg_log_rc]], [[YMEP.SectorCost.sigma_pos]], [[YMEP.SectorCost.rc_lt_one]], [[YMEP.SectorCost.rc_eq_one_iff]], [[YMEP.SectorCost.mass_from_signed_cost]], [[YMEP.HeatKernel.casimirSU2_fund]], [[YMEP.HeatKernel.casimirSU2_min_charged]]. The local Lean statements verify the scalar spectral and mass algebra; matrix-coefficient orthogonality is the analytic step used above.

### Postulate 4: Antiparticles are mirror knots

$$N \to -N \;\Longrightarrow\; \delta_{\rm slip}\to-\delta_{\rm slip},\qquad m_{\bar p} = m_0\,|{-N}-\delta_{\rm slip}| = m_p,$$

as required by CPT invariance (§8).

### Postulate 5: The neutral sector is a rank-2 elimination of the strand step

The neutral twist triple $(0,0,0)$ has no charge, no lattice pinning and no tree-level cost. Its mass is the second-order correction left when the heavy block of the knot spectrum is eliminated (Feshbach–Schur partitioning). The heavy block is $\kappa$ times the transfer matrix $P=\begin{psmallmatrix}0&1\\1&2\end{psmallmatrix}$ of the strand tiling (§7.5), the couplings of the three neutral states to it are $c$ times an isometry, with $c=(\alpha/2\pi)m_0$ (a coupling with the dimension of mass: the prescribed dimensionless vertex amplitude $\alpha/2\pi$, separate from the positive heat-kernel weight $\alpha$ and from a unitary holonomy, times $m_0$), and $\kappa=d\,D\,m_0(1+\delta_e)$ (the energy of the intermediate state: one unit knot, of mass $m_0(1+\delta_e)=m_e$, in each of the $d\times D$ coordinates of the bond).

---

## 3. Dimensionless invariants and their mesh realization

The formula for $m_0$ uses six integers: $d$, $\mathrm{Lk}$, $D$, $N_c$, $\dim\mathrm{SO}(6)$ and $N_c^d$. They are read off the mesh.

### 3.1 Mesh readouts

The companion construction uses $a>0$ and integer indices $(q,r,k)$, with $d_k=k\bmod2$:
$$P_a(q,r,k)=a\left(q+\frac r2+\frac{d_k}2,\ \sqrt3\left(\frac r2+\frac{d_k}6\right),\ \frac{k\sqrt6}{3}\right).$$
The basal equation $q^2+qr+r^2=1$ has exactly the six solutions $(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)$. The complete three-dimensional contact census has twelve neighbours at each site. Their normalized state space has tangent space $V=\{x\in\mathbb R^{12}:\sum_jx_j=0\}$ and hence dimension eleven. The four independent displacement and layer-mixing moments define a rank-four map $V\to\mathbb R^4$, so rank–nullity gives a seven-dimensional kernel. Scaling $a$ changes neither these dimensions nor the ribbon's integer charge. These are the objects supplying $D=11$ and its decomposition; the layer-mixing coordinate and the primitive linking number are different constructions.

On the AB mesh:

- the translations of the actual mesh span $\mathbb{R}^3$: $d = 3$;
- the primitive ribbon has linking number $\mathrm{Lk}=1$;
- each site has twelve neighbours, $z = 12$; the normalised neighbour-state space has dimension $z-1 = 11 = D$;
- the 11 state coordinates split into $3$ displacement moments, $1$ layer-mixing moment and a residual kernel of dimension $7$: $D = 3+1+7$;
- the conformal group of $S^n$ is $\mathrm{SO}(n+1,1)$ of dimension
$$\dim\mathrm{SO}(n+1,1) = \frac{(n+1)(n+2)}{2} = \binom{n+2}{2},$$
giving $N_c = \dim\mathrm{SO}(4,1) = 10$ for $n=3$ and $\dim\mathrm{SO}(5,1) = \dim\mathrm{SO}(6) = 15$ for $n=4$; the Kauffman level is $k = z-2 = 10 = N_c$;
- an AB block with $N_c$ sites per dimension has $N_c^d = 10^3 = 1000$ sites.

**Table 1.**

| Integer | Value | Mesh readout |
|---|---|---|
| $d$ | $3$ | spatial span of the mesh |
| $\mathrm{Lk}$ | $1$ | primitive ribbon linking |
| $D$ | $11$ | $z-1$; $=3+1+7$ |
| $N_c$ | $10$ | $\dim\mathrm{SO}(4,1)=\binom{5}{2}$; $z-2$ |
| $\dim\mathrm{SO}(6)$ | $15$ | $\binom{6}{2}$ |
| $N_c^d$ | $1000$ | sites of the AB block |

> **Formal verification:** [[YMEP.MeshInt.mesh_tuple_eq_m0_integers]] (the readout tuple equals the integers of the $m_0$ formula), [[YMEP.MeshInt.volume_is_power]] ($10^3=1000$), [[YMEP.MeshInt.bond_from_neighbours]], [[YMEP.MeshInt.residual_from_moments]], [[YMEP.MeshInt.bond_decomposition]] ($11=3+1+7$), [[YMEP.MeshInt.conformalDim_eq_choose]], [[YMEP.MeshInt.conformal_readouts_choose]] ($10=\binom52$, $15=\binom62$), [[YMEP.MeshInt.m0_prefactor_from_readouts]], [[YMEP.MeshInt.coordination_readouts]], [[YMEP.MeshInt.kauffman_level_is_coordination]], [[YMEP.MeshInt.crossing_eq_conformal]], [[YMEP.MeshInt.Nc_three_routes]]; mesh: [[mesh:MeshNeighborStates.all_mesh_integer_readouts]], [[mesh:MeshDimensionless.mesh_dimensionless_convergence]].

All six integers are supplied by this realization. Downstream equations depend on the readouts and stated operator relations, not on the edge length or embedding coordinates. The construction of the mesh and the derivation of its readouts are given in the mesh companion (Nelson 2026) and are cited, not repeated, here. The values $D=11$ and $\dim\mathrm{SO}(6)=15$ agree with eleven-dimensional supergravity (Cremmer–Julia–Scherk 1978) and with the Pati–Salam group (Pati–Salam 1974).

---

## 4. Derivation of $m_0$

### 4.1 The mass quantum

> **Proposition (mass quantum under the stated identifications).** *The mass scale obtained from the heat-kernel weight, generator normalization and radiative prescription is*
>
> $$m_0 = \frac{\mathrm{Lk}\cdot N_c^{\,d}}{\dim\mathrm{SO}(6)}\cdot M^*_{\mathrm{Pl}}\cdot \alpha^{D}\cdot\Big[1+\alpha\cos^2\!\Big(\frac{\pi}{N_c}\Big)\big(1+\alpha(1-D)\big)\Big],\qquad M^*_{\mathrm{Pl}}=\frac{M_{\mathrm{Pl}}}{\sqrt{8\pi}},\; M_{\mathrm{Pl}}=\sqrt{\hbar c/G}.$$

The factors are developed in §4.2–§4.5. The dimensionless cost $\sigma_c=-\log r_c$ and the weight $r_c=e^{-\sigma_c}$ are distinct. The mass prescription uses the weight $e^{-D\sigma_c}$ multiplied by the Planck scale and the generator factor; it does not identify a logarithmic cost directly with $\alpha^D$. This conversion is the physical identification in Postulate 3.

> **Formal verification:** [[YMEP.M0.m0Formula]] is this expression; [[YMEP.PlanckConv.m0S_derived]] ($m_0$ equals the generator mass times the radiative bracket).

### 4.2 The factor $\alpha^D$: area law and dimensional transmutation

**Conditional scale descriptions.** The factor $\alpha^D$ ($D=11$) has the following lattice-weight and one-loop continuum representations. Matching them is an additional physical assumption; a nonperturbative RG trajectory connecting the specified actions is not derived here:

**(1) Infrared (IR) strong-coupling lattice area law.** In the confining infrared regime at the mesh scale, the gauge theory exhibits an area law for Wilson loops. In the character expansion of the lattice heat kernel on the $D=11$ coordinate bonds, the transfer weight per plaquette for a sector of positive Casimir $C$ is $r_c(C,\beta)=e^{-C/(2\beta)}$. The identification $r_c = \alpha$ uniquely fixes the effective lattice coupling to $\beta_\alpha = C/(2\ln(1/\alpha))$ for every $\alpha\in(0,1)$. For the fundamental of $\mathrm{SU}(2)$ ($C=3/2$), $\beta_\alpha \approx 0.1524 \ll 1$. This places the lattice theory deep in the strong-coupling confinement regime ($\beta \to 0$), where the character expansion converges rapidly and the factorized product weight $w = r_c^D = \alpha^D$ across $D=11$ plaquettes is the exact product under that factorization, used as a leading area-law prescription rather than an exact full Wilson-loop expectation:
$$w = r_c^{D} = \alpha^{D},\qquad -\log w = \frac{D\,C}{2\beta_\alpha} = D\ln\frac1\alpha .$$

**(2) Ultraviolet (UV) continuum dimensional transmutation.** Conversely, at the high-energy Planck cutoff $M = M^*_{\mathrm{Pl}}$, asymptotic freedom ensures that the continuum gauge coupling is weak ($\alpha_g(M) \ll 1$). Running at one loop, the inverse coupling $\alpha_g^{-1}(\mu)=\alpha_g^{-1}(M)-\tfrac{b}{2\pi}\ln(M/\mu)$ defines the one-loop pole scale $\Lambda = M\exp(-2\pi/(b\,\alpha_g(M)))$. Identifying this dynamically transmuted mass scale with the area-law scale $\Lambda = M\alpha^{D}$ gives:
$$\Lambda = M\alpha^{D}\iff \frac{2\pi}{b\,\alpha_g(M)} = D\ln\frac1\alpha .$$
For pure $\mathrm{SU}(2)$ Yang–Mills ($b = 22/3$), $D\ln(1/\alpha) \approx 54.12$, fixing the bare UV gauge coupling at the Planck scale to $\alpha_g(M^*_{\mathrm{Pl}}) = \frac{2\pi}{b D \ln(1/\alpha)} \approx 0.0158 \ll 1$.

The values $\alpha_g(M^*_{\mathrm{Pl}})\approx0.016$ and $\beta_\alpha\approx0.15$ therefore need not conflict: they refer to different effective couplings and regimes. The displayed equalities fix a compatible scale prescription, but do not prove lattice–continuum matching or identify a one-loop pole with the physical Yang–Mills mass gap. The quantitative nonlinear-chain discretization estimate in §6.1 addresses the strand action; carrying a physical mass normalization along the Yang–Mills trajectory is a separate matching problem.

**Independent coordinates.** With the product-weight assumption on the $D=11$ coordinates, each factor equal to $\alpha$, the product is $\alpha^D$. Permutation symmetry alone would not imply factorization.

> **Formal verification:** [[YMEP.HeatKernel.rc_betaAlpha]], [[YMEP.AlphaStructure.exists_unique_beta]], [[YMEP.HeatKernel.area_law]], [[YMEP.HeatKernel.alphaD_area_law]], [[YMEP.HeatKernel.betaAlpha_strong_coupling]], [[YMEP.Ops.exchangeable_prod]], [[YMEP.Ops.alphaD_bond]], [[YMEP.Transmutation.running_pole]], [[YMEP.Transmutation.Lambda_eq_alphaPow_iff]], [[YMEP.Transmutation.Lambda_eq_wilsonDiag]]; the chain from these hypotheses to $m_0$ is [[YMEP.V2Chain.chain_area]]; $\alpha^{11}\in(3.12477,3.12478)\times10^{-24}$: [[YMEP.M0Num.alpha11_bounds]].

### 4.3 The prefactor $\mathrm{Lk}\,N_c^d/\dim\mathrm{SO}(6)=1000/15$

The heat-kernel trace at vanishing proper time is the trace of the identity, the dimension of the space. On the lattice $(\mathbb{Z}/10)^3$ it is $10^3 = 1000$; on the adjoint of $\mathrm{SO}(6)$, with basis $e_{ij}$ labelled by the pairs $\{i,j\}\subset\{1,\dots,6\}$, it is $\binom62 = 15$. Their ratio is $1000/15$.

The permutations of the six coordinates act transitively on the 15 pairs. A total weight $V$ attributed to the generators and averaged over the permutation group (the symmetrisation operator) is $V/15$ for each generator, whatever the initial attribution. Each of the $10^3$ sites contributes the scale $\Lambda=M\alpha^{D}$ of §4.2. The mass attributed to one generator is therefore
$$\frac{1000}{15}\,M\,\alpha^{D}.$$

> **Formal verification:** [[YMEP.PlanckConv.heatTrace0_lattice]], [[YMEP.PlanckConv.heatTrace0_adjoint]], [[YMEP.PlanckConv.trace_ratio]], [[YMEP.PlanckConv.pairs_transitive]], [[YMEP.PlanckConv.uniform_share]], [[YMEP.PlanckConv.symmetrised_share]], [[YMEP.PlanckConv.siteScale_eq]], [[YMEP.PlanckConv.m0_derived]], [[YMEP.PlanckConv.genMass_invariant_sum]], [[YMEP.PlanckConv.genMass_eq]], [[YMEP.PlanckConv.generator_mass_from_sites]], [[YMEP.PlanckConv.m0_eq_generator_mass_mul_bracket]].

### 4.4 The reduced Planck mass

The Einstein–Hilbert action of a metric with coefficient $1/K^2$ (Robinson 2006), $K^2 = \frac{2(D_{\mathrm{st}}-2)}{D_{\mathrm{st}}-3}\mathrm{Vol}(S^{D_{\mathrm{st}}-2})G$, gives in spacetime dimension $D_{\mathrm{st}}=d+1=4$ (where $d=3$ is the spatial dimension of §3.1), with $\mathrm{Vol}(S^2)=4\pi$, the coefficient $1/(16\pi G)$. Writing the action as $\tfrac12M^2R$, with the same factor $\tfrac12$ as for a canonically normalised field, gives
$$M^2=\frac{1}{8\pi G},\qquad M^*_{\mathrm{Pl}}=\frac{M_{\mathrm{Pl}}}{\sqrt{8\pi}}.$$
Numerically $M^*_{\mathrm{Pl}}\in(2.43532,2.43533)\times10^{21}$ MeV.

> **Formal verification:** [[YMEP.PlanckConv.K_sq_d4]], [[YMEP.PlanckConv.reduced_planck_sq]], [[YMEP.PlanckConv.reduced_planck_eq]], [[YMEP.V2Constants.mPlStar_sq]], [[YMEP.V2Constants.mPlStar_bounds]]; the ratio $m_\mu/m_0$ is $207$ within $10^{-3}$ for the factor $\sqrt{8\pi}$ and more than $0.2$ from every integer for the factors $1$, $\sqrt{4\pi}$, $\sqrt{16\pi}$ ([[YMEP.PlanckConv.integrality_selects_8pi]], [[YMEP.PlanckConv.ratio_eight_pi]], [[YMEP.PlanckConv.sqrt8pi_bounds]]).

### 4.5 The radiative factor

**Loop factor.** The coupling of a sector with one self-linking charge $+1$ and $D$ screening charges $-1$ enters through the determinant
$$\det\!\big(1+\alpha\,\mathrm{diag}(+1,\underbrace{-1,\dots,-1}_{D})\big)=(1+\alpha)(1-\alpha)^D = 1+\alpha(1-D)+O(\alpha^2).$$
The one-loop gauge function has the same structure, $+11N_c$ (gauge self-interaction) against $-2N_f$ (matter screening), while the Coleman–Hill theorem concerns a topological mass term in $2+1$ dimensions. Neither comparison proves the present correction for four-dimensional Yang–Mills theory. The determinant and overlap specify the correction used in this model; terms beyond the displayed order are not included.

**Geometric weight.** For a closed two-strand braid $\sigma^N$ with Burau parameter $t$ the amplitude $\langle v,\mathrm{diag}(1,t)^Nv\rangle$ for $v=(1,1)/\sqrt2$ is
$$\mathrm{amp}_N(t) = \frac{1+t^N}{2} = \frac{1+t}{2}\,\Delta_N(t),\qquad \Delta_N(t)=\frac{t^N+1}{t+1},$$
the Alexander polynomial of the $(2,N)$ torus knot (Burau 1935; Squier 1984; Okamoto, arXiv:1611.08370); the Jones index values $4\cos^2(\pi/n)$ and the loop weight $2\cos(\pi/n)$ are the same geometric weight (Lomonaco et al. 2006). At $N=1$ and $t=e^{2\pi i/n}$, $|\mathrm{amp}_1|^2=\cos^2(\pi/n)$ (Malus' law for two unit directions at angle $\pi/n$). For $n=N_c=10$,
$$\cos^2\!\frac{\pi}{10}=\frac{5+\sqrt5}{8}\in(0.9045,0.9046).$$
The geometric weight of the radiative factor and the lock criterion of §5.2 are the same operator.

**Result.** $f_{\mathrm{rad}} = 1+\alpha\cos^2(\pi/10)\,(1+\alpha(1-D))\in(1.006118,1.006120)$, with $1+\alpha(1-D)\in(0.92702,0.92703)$. Replacing the coefficient $+\alpha$ by the standard $3\alpha/(4\pi)$ would move the muon row by more than $3\sigma_{\mathrm{eff}}$.

> **Formal verification:** [[YMEP.Ops.det_charge_matrix]], [[YMEP.Ops.hasDerivAt_chargeDet]], [[YMEP.Ops.amp_eq_alexander]], [[YMEP.Ops.normSq_amp_one]], [[YMEP.Ops.normSq_amp_one_ten]], [[YMEP.M0.cos_sq_pi_div_ten]], [[YMEP.Radiative.overlap_sq_eq_cos_sq]], [[YMEP.Radiative.loop_factor_eq]], [[YMEP.Radiative.f_rad_is_bracket]], [[YMEP.Radiative.f_rad_gt_one]], [[YMEP.M0Num.beta2loop_bounds]], [[YMEP.M0Num.frad_bounds]], [[YMEP.Resid.two_loop_standard_shift]].

### 4.6 Result and uncertainty

$$m_{0,\mathrm{bare}}=\tfrac{1000}{15}M^*_{\mathrm{Pl}}\alpha^{11}=0.50732\ \mathrm{MeV},\qquad m_0=m_{0,\mathrm{bare}}\,f_{\mathrm{rad}}=0.51043\ \mathrm{MeV},$$
with $m_0\in(0.510425,0.510429)$. The ratio to the muon mass is $m_\mu^{\rm meas}/m_0\simeq207.0001$. With $\alpha$ held fixed and to first order in the uncertainty of $G$, the propagated scale uncertainty is
$$\frac{\sigma_{m_0}}{m_0}=\frac12\frac{\delta G}{G}=1.1237\times10^{-5},\qquad \sigma^{(i)}_{m_0}=\sigma_{m_0}\,N_i\quad(\text{leading-integer response; }2N\text{ for the pair}).$$

The uncertainty $\sigma_{m_0}/m_0$ originates from $G$ and is a single common-mode scale factor shared across all particle predictions. When evaluating each particle individually in Table 3, $\sigma_{m_0}^{(i)}$ provides the diagonal marginal scale uncertainty for that row. The exact scale response $\sigma_{m_0}|N_i+\delta^{(i)}_{\mathrm{slip}}|=(\sigma_{m_0}/m_0)\,m_{{\rm pred},i}$ differs only by the relative size of the slip. It is used only in the sensitivity check of §9.3, not in the certified rows. In a joint multi-particle analysis, this shared scale is treated via the rank-1 covariance matrix $C = D + vv^T$ (§9.3), which gives the covariance discrepancy and Mahalanobis radius described in §9.3.

> **Formal verification:** [[YMEP.M0Num.m0bare_bounds]], [[YMEP.M0Num.m0_bounds_constants]], [[YMEP.M0Num.muon_ratio_bounds]], [[YMEP.M0Num.muon_round]], [[YMEP.V2Constants.sigmaM0_rel_value]], [[YMEP.Strand.sigmaM0_rel_bounds]].

The quoted narrow numerical enclosure evaluates the formula at the central values of the inputs. Table 3 and its downstream certificates use the original programs' rounded conversions ($\hbar=1.054571817\times10^{-34}$ J s and $1\,{\rm eV}/c^2=1.78266192\times10^{-36}$ kg), denoted `BR.m0S`. They give $m_0=0.510426608981925\ldots$ MeV; exact SI conversions instead give $0.510426608672186\ldots$ MeV. The difference is numerical conversion rounding, not a physical correction. Both lie inside Appendix C's central enclosure. It is not an experimental uncertainty on $m_0$. In particular, $m_0=0.510426609\pm10^{-8}$ MeV in Appendix C describes computational enclosure, while propagation of the uncertainty in $G$ gives approximately $5.74\times10^{-6}$ MeV. Possible error from the model's truncated radiative prescription is a third, distinct issue.

### 4.7 The chain as a whole

The steps of §4.2–§4.5 are collected in one statement: if the per-plaquette ratio of the charged sector equals $\alpha$ at the unique $\beta_\alpha$ and the area is $D=11$, then $m_0=\tfrac{1000}{15}M^*_{\mathrm{Pl}}\,w\,[1+\alpha\cos^2(\pi/10)(1+\alpha(1-D))]$ with $w=\alpha^{11}$.

> **Formal verification:** [[YMEP.V2Chain.chain_area]], [[YMEP.V2Chain.hypsAreaFundamental_strong]].

### 4.8 Mass–energy equivalence

Energy and mass are equivalent, not identical. The construction computes an energy: the heat-kernel charge cost of a knot, a static configuration, evaluated in its own rest frame. Mass–energy equivalence assigns to that rest energy the invariant mass $m$ with the same rest energy, $E_0=mc^2$, so $E_0(N)=m_0|N+\delta_{\mathrm{slip}}(N)|c^2$. The equivalence holds for rest energy only: a moving particle carries $E=\gamma mc^2$, a massless excitation transports $E=pc$, and for bound composites the invariant mass includes the binding contribution. In boundary units ($c=1$) $E_0$ and $m(N)$ have the same numerical value, so the entries of Table 3 are rest masses, each equivalent to the rest energy of its knot. The slip $\delta_{\mathrm{slip}}$ is an internal binding correction contained in that rest energy.

---

## 5. The stable spectrum

### 5.1 Odd winding numbers

The closure of the two-strand braid $\sigma^N$ is the $(2,N)$ torus link. Its permutation $\mathrm{swap}^N$ has $\gcd(2,N)$ cycles (components of torus links: Adnan et al. 2025): one component (a knot) for odd $N$, two components for even $N$. A particle is a single closed knot, so $N$ odd is necessary. Mirror knots have the same components, $\gcd(2,-N)=\gcd(2,N)$.

> **Formal verification:** [[YMEP.AlexanderStab.components_eq_gcd]], [[YMEP.AlexanderStab.alexanderZ_neg]], [[YMEP.AlexanderStab.alexanderZ_one]], [[YMEP.AlexanderStab.stabZ_neg]].

**Relative holonomy cost.** The one-dimensional reduced Burau representation sends the two-strand generator to $-t$ (the unreduced two-dimensional representation has eigenvalues $1,-t$ and determinant $-t$), so the closure of $\sigma^N$ has holonomy $h_N=(-t)^N$, which at the trivial Bloch phase $t=1$ is $(-1)^N$. A sector of charge $N$ costs, relative to the unit charge,
$$\mathrm{cost}(N)=1-\mathrm{Re}\bigl(h_1^{-1}h_N\bigr)=1+(-1)^N .$$
It vanishes exactly for odd $N$. This is the Wilson-loop cost of one mesh with the reference phase $z_0=-1$; the mesh admits both parities, with $z_0=1$ even and $z_0=-1$ odd minimal, so $z_0$ is fixed by the exchange statistics of the knot.

**Exchange phase on a ring.** A knot carried once around a ring that holds $N-1$ identical knots acquires the phase $e^{i\theta(N-1)}$, with $\theta$ the exchange phase. Writing the knots as fermions through the Jordan–Wigner transformation (a fermionic sector is a further choice, motivated by Coleman 1975 and Finkelstein–Rubinstein 1968, not a general theorem for every framed soliton) gives $\theta=\pi$, and the cost of the loop is
$$1-\cos\bigl(\pi(N-1)\bigr)=1+(-1)^N .$$
This is Leggett's parity theorem for spinless fermions on a ring: the ground-state energy is minimal at zero flux for odd $N$ and at half a flux quantum for even $N$ (Loss, Phys. Rev. Lett. 69, 343 (1992)). For bosons ($\theta=0$) the cost vanishes for every $N$ and selects nothing. The two forms of the cost, the Burau holonomy and the fermionic ring, are equal.

> **Formal verification:** [[YMEP.StabPhase.ringPhase_fermion]], [[YMEP.StabPhase.ringCost_pi_zero_iff]], [[YMEP.StabPhase.ringCost_pi_eq]], [[YMEP.StabPhase.ringCost_zero]], [[YMEP.StabPhase.ringCost_pi_succ]], [[YMEP.StabPhase.ringCost_pi_values]], [[YMEP.StabPhase.hol_one]], [[YMEP.StabPhase.burauCost_eq]], [[YMEP.StabPhase.burauCost_zero_iff]], [[YMEP.StabPhase.burauCost_eq_ring]], [[YMEP.Ops.burau2_det]], [[YMEP.Ops.burau2_trace]], [[YMEP.Ops.alexander_from_reducedBurau]].

### 5.2 LOCKED and FREE knots

For the $(2,N)$ torus knot the Alexander polynomial is $\Delta_N(t)=(t^N+1)/(t+1)$. At the Alexander evaluation phase $\zeta=e^{2\pi i/N_c}$, $N_c=10$ (an evaluation point of the polynomial, distinct from the slip parameter $\varphi_{\rm Zak}$ of §6.3):
$$\Delta_N(\zeta)=0\iff \zeta^N=-1\iff |N| \bmod 10 = 5 .$$
Admissible odd knots with $\Delta_N(\zeta)=0$ are **LOCKED** (commensurate with the mesh: called pinned in the model); the others are **FREE** (called sliding). This polynomial classification alone does not prove an Aubry transition or dynamical stability for the specified strand action. The first LOCKED odd integers are $5, 15, 25,\ldots$. For general $q$ the first LOCKED knot is $N=q/2$ when $q\equiv2 \pmod 4$, because $\zeta_q^{q/2}=-1$.

> **Formal verification:** [[YMEP.AlexanderStab.alexanderZ_zero_iff]], [[YMEP.AlexanderStab.stabZ_locked_iff]], [[YMEP.M0.zeta_pow_eq_neg_one_iff]], [[YMEP.M0.alexander_zero_iff]], [[YMEP.M0.stab_locked_iff]], [[YMEP.M0.locked_upto_40]], [[YMEP.StabPhase.locked_first]], [[YMEP.StabPhase.zeta_primitive]].

### 5.3 The order of the phase

**Why $q=10$.** Two covariant translations $A,B$ of a lattice in a gauge background commute up to the holonomy of the loop they span, $AB=\omega BA$ (magnetic translations, Zak 1964). Taking determinants on a magnetic cell of $n$ sites gives $\omega^n=1$, so the order $q$ of $\omega$ divides $n$. The mesh cell has $n=N_c=10$ sites per dimension ($10^3=1000$, §3.1); thus $q\in\{1,2,5,10\}$. The classification of §5.2 is non-degenerate (both classes occur and $\Delta_N(\zeta_q)$ is defined with $\zeta_q\ne-1$) only for $q=10$:

- $q=1$: $\zeta=1$, no odd $N$ has $\zeta^N=-1$;
- $q=2$: $\zeta=-1$, where the displayed quotient is undefined; for odd $N$ the polynomial continuation has the finite nonzero value $\Delta_N(-1)=N$;
- $q=5$: every power of $\zeta_5$ is a fifth root of unity, so $\zeta^N=-1$ never holds;
- $q=10$: $\zeta^5=-1$ and $\zeta\ne-1$.

**Four counts of ten.** The symmetric-unitary parameters of a four-valent crossing ($\dim\{U\in U(4):U=U^{T}\}=4\cdot5/2=10$), the conformal-group dimension $\dim\mathrm{SO}(4,1)=10$, the unit-width vertex strength of §6.2, and the lattice side all equal $10$; the Bloch phases of a ring of that many sites are the tenth roots of unity.

**Test with the lightest LOCKED knot.** The first LOCKED knot $N=q/2$ is the up quark. With $q=10$ its mass is $m_u\in(2.157,2.158)$ MeV (measured $2.16\pm0.07$ MeV); $q=6,14,18$ give masses more than $0.9$ MeV from $2.16$.

> **Formal verification:** [[YMEP.StabPhase.bloch_phases]], [[YMEP.StabPhase.weyl_det]], [[YMEP.StabPhase.order_dvd_cell]], [[YMEP.StabPhase.nondegenerate_ten]], [[YMEP.StabPhase.not_nondegenerate_one]], [[YMEP.StabPhase.zeta_one]], [[YMEP.StabPhase.zeta_two]], [[YMEP.StabPhase.not_nondegenerate_two]], [[YMEP.StabPhase.not_nondegenerate_five]], [[YMEP.StabPhase.nondegenerate_only_ten]], [[YMEP.StabPhase.holonomy_fixes_order]], [[YMEP.StabPhase.compat_zeta]], [[YMEP.StabPhase.lattice_side_ten]], [[YMEP.StabPhase.phase_order_ten]], [[YMEP.StabPhase.upMass_formula]], [[YMEP.StabPhase.upMass_inner]], [[YMEP.StabPhase.upMass_bounds]], [[YMEP.StabPhase.two_over_pi_arctan_two]], [[YMEP.StabPhase.upMass_ten]], [[YMEP.StabPhase.upMass_six]], [[YMEP.StabPhase.upMass_fourteen]], [[YMEP.StabPhase.upMass_eighteen]].

### 5.4 Odd-integer quantisation and its error bound

The model assigns to a measured mass $m$ the nearest odd integer $N=\mathrm{nearestOdd}(m/m_0)$. It satisfies $|N-m/m_0|\le1$, hence the relative error is at most $m_0/m$, and $\le1/2000$ for $m/m_0\ge2000$ (charm, bottom, top, $W$, $Z$, Higgs). At most one odd integer lies within distance $<1$ of a real number. If $3m_0\le\sigma$, $|N_{\mathrm{eff}}-N|<1$ and $|\delta|\le2$, the pull is $<1$; for charm, bottom, top, $W$, $Z$, $H$ one has $\sigma/m_0\ge3$ with the measurement uncertainties used here, whereas for $\tau$, $u$, $d$, $s$ one has $\sigma/m_0<2$ (testable rows).

> **Formal verification:** [[YMEP.OddSpectrum.nearestOdd_odd]], [[YMEP.OddSpectrum.abs_nearestOdd_sub_le]], [[YMEP.OddSpectrum.rel_err_le]], [[YMEP.OddSpectrum.rel_err_le_of_ge_2000]], [[YMEP.OddSpectrum.heavy_Ncalc_ge_2000]], [[YMEP.NLocked.odd_unique]], [[YMEP.NLocked.candidates_subsingleton]], [[YMEP.NLocked.z_lt_one_of_sigmaN_ge_three]], [[YMEP.NLocked.sigmaN_heavy]], [[YMEP.NLocked.sigmaN_testable]].

---

## 6. The strand equation

For the specified charged branches, the mass prescription is
$$m(N)=m_0\,\bigl|N+\delta_{\mathrm{slip}}(N)\bigr|,\qquad \delta_{\mathrm{slip}}=\begin{cases}0 & \text{breather (mass } 2Nm_0),\\ \delta_e(R^*) & N=1,\\ \delta_{PN}(N) & N\le N_c,\ \text{LOCKED},\\ \delta_{\mathrm{vertex}}+\delta_{\mathrm{Friedel}}+\delta_{\mathrm{sector}} & \text{otherwise (extended phase-slip branch)}.\end{cases}$$
For a breather the separate mass rule is $m_{\rm br}(N)=2Nm_0$; setting its slip to zero does not remove the factor of two. For all non-breather states the displayed $m_0|N+\delta|$ rule applies. The final offset branch also applies to LOCKED labels above $N_c$, including bottom and $W$; LOCKED/FREE describes the Alexander classification, whereas the pinning branch is restricted to $N\le N_c$. The offsets are phase slips relative to the strand structure. This section derives each term; the parameters $\xi$, $\varphi_{\mathrm{Zak}}$, $\varphi_{\mathrm{geom}}$, $K_F$, $A_F$ are fixed by $\alpha$ and the integers of §3, and, for $A_F$ (through $R^*$), by the muon anchor $N_\mu=207$ of §7.1.

> **Formal verification:** the equation is one definition, [[YMEP.StrandEq.massV]], with [[YMEP.StrandEq.deltaSlipV]]; checks: [[YMEP.StrandEq.mass_breather]], [[YMEP.StrandEq.mass_electron]], [[YMEP.StrandEq.mass_up_quark]], [[YMEP.StrandEq.delta_muon_zero]], [[YMEP.StrandEq.locked_le_ten]], [[YMEP.StrandEq.deltaFree_abs_le_two]], [[YMEP.PhaseSlip.abs_deltaSlip_le]] ($|\delta_{\mathrm{slip}}|\le2$), [[YMEP.AlphaParams.massFromOffset]] ($m_0(N+(m/m_0-N))=m$).

### 6.1 The strand as a pinned elastic chain

A closed strand on the mesh is an elastic chain in the periodic potential of the mesh (Frenkel–Kontorova model, the discrete sine-Gordon chain: Braun–Kivshar 1998, ref. 4; Krajewski et al. 2003). After scaling the spatial coordinate by the kink width, its continuum limit is the sine-Gordon equation $\varphi''=\sin\varphi$.

**Kink.** The static kink $\varphi(x)=4\arctan e^{x}$ solves $\varphi''=\sin\varphi$ with $\varphi(-\infty)=0$, $\varphi(+\infty)=2\pi$; it satisfies the first-order (Bogomolny) equation $\varphi'=2\sin(\varphi/2)$, with $\sin(\varphi/2)=\operatorname{sech}x\,$ and $\cos(\varphi/2)=-\tanh x$. With elastic constant $g>0$, the unscaled profile is $\varphi_g(x)=4\arctan e^{x/\sqrt g}$ and the energy $\int[\tfrac g2\varphi'^2+(1-\cos\varphi)]\,dx$ equals $8\sqrt g$, the kink energy $\varepsilon_k$. The tails decay as $e^{-|x|}$ in the rescaled coordinate, or $e^{-|x|/\sqrt g}$ in the unscaled coordinate. A sine-Gordon breather solves the time-dependent equation and has frequency-dependent binding energy (Torrielli 2022, ref. 47). Cancellation of opposite constituent slips is an algebraic identity; it does not imply additive bound-state energy. The branch called “breather” in the programs instead prescribes a two-constituent mass $2Nm_0$, without deriving a breather frequency or binding energy from this action.

**Energy bound from the strand action.** The energy density in the preceding paragraph admits an exact square completion for every phase $\varphi$ and slope $v$:
$$\mathcal E_g(\varphi,v)=\frac g2v^2+1-\cos\varphi
=\frac12\left(\sqrt g\,v-2\sin\frac\varphi2\right)^2
+2\sqrt g\,v\sin\frac\varphi2.$$
The opposite sign gives the corresponding negative calibration. Hence
$$\mathcal E_g(\varphi,v)\ge\left|2\sqrt g\,v\sin\frac\varphi2\right|,\qquad
\mathcal E_g=2\sqrt g\,v\sin\frac\varphi2
\iff\sqrt g\,v=2\sin\frac\varphi2.$$
Along a differentiable phase profile the calibration is the derivative of $-4\sqrt g\cos(\varphi/2)$. For the unit-kink endpoints $0$ and $2\pi$, this primitive changes by $8\sqrt g$; the explicit profile above satisfies the equality condition. Thus the local bound and unit-kink saturation follow from the stated strand action. Saturation in a general closed, interacting winding sector requires a separate admissible solution.

On the full-line admissible class of $C^1$ phases with continuous slope, finite energy and limits $0$ and $2\pi$, integration of the calibration proves the exact global excess
$$E_g[\varphi]=8\sqrt g+\frac12\int_{\mathbb R}(\sqrt g\,\varphi'-2\sin(\varphi/2))^2dx.$$
The explicit kink belongs to this class and attains the lower bound. This is a global variational minimum for the stated unit-wall problem.

> **Formal verification:** [[YMEP.KinkVariational.energy_excess]], [[YMEP.KinkVariational.energy_lower_bound]], [[YMEP.KinkVariational.attained_minimum]].

**Attained nonlinear boundary action.** The same pinned density has an exact half-line reduction (Mussardo–Riva–Sotkov, ref. 91; the corresponding fractional-fluxon profile also occurs in Josephson junctions, Monaco et al., ref. 92). For $u(0)=a$, $u(\infty)=0$ and finite energy,
$$E_g[u]=B_g(a)+\frac12\int_0^\infty\left(\sqrt g\,u'+2\sin\frac u2\right)^2dx,\qquad B_g(a)=4\sqrt g(1-\cos(a/2)).$$
For every $|a|<2\pi$ the profile $u(x)=4\arctan[\tan(a/4)e^{-x/\sqrt g}]$ is admissible and attains $B_g(a)$. This eliminates the nonlinear bulk while retaining its cosine potential. The reduced flux and linear response are
$$B_g'(a)=2\sqrt g\sin(a/2)=-g u'(0),\qquad B_g''(a)=\sqrt g\cos(a/2).$$
The response entering a linear scattering connection is the second derivative. For this profile, truncating the integral at $T$ subtracts exactly $B_g(u(T))$, with $0\le B_g(u(T))\le8\sqrt g\tan^2(a/4)e^{-2T/\sqrt g}$. The trace interval and vacuum boundary condition specify the variational problem.

> **Formal verification:** [[YMEP.NonlinearBoundary.energy_excess]], [[YMEP.NonlinearBoundary.energy_lower_bound]], [[YMEP.NonlinearBoundary.attained_minimum_for_trace]], [[YMEP.NonlinearBoundary.boundary_response]], [[YMEP.NonlinearBoundary.response_hasDeriv]], [[YMEP.NonlinearBoundary.truncated_profile_energy]], [[YMEP.NonlinearBoundary.tail_action_bound]].

**Bare and binding energies.** Write $E_{\rm total}=E_{\rm bare}+V_{\rm bind}$. A bound on the bare energy transports as
$$\frac{E_{\rm total}}{c_{\rm light}^2}\ge m_0|N|+\frac{V_{\rm bind}}{c_{\rm light}^2}.$$
On a branch with $N+\delta\ge0$, a derived interaction energy $V_{\rm bind}=m_0c_{\rm light}^2\delta$ would give $m=m_0|N+\delta|$ from a bare mass $m_0N$. The existing negative Peierls–Nabarro offset places the $N=5$ mass below $5m_0$; the same unshifted, calibrated helicity bound therefore cannot be imposed on that full corrected energy. This distinguishes a bare reference cost from an interaction correction. The framing-phase extension construction in §2 derives this shift for its own action. The fluctuation and kernel reductions below connect the pinned action to quadratic mode actions; matching their physical boundary data and coefficient to the full interacting rest energy is the next reduction.

> **Formal verification:** [[YMEP.StrandEnergy.completion_plus]], [[YMEP.StrandEnergy.completion_minus]], [[YMEP.StrandEnergy.density_bound]], [[YMEP.StrandEnergy.saturation_plus_iff]], [[YMEP.StrandEnergy.calibration_primitive]], [[YMEP.StrandEnergy.kink_saturates]], [[YMEP.StrandEnergy.kink_density_eq]], [[YMEP.HelicityCompatibility.up_offset_bounds]], [[YMEP.HelicityCompatibility.up_mass_below_bare]], [[YMEP.HelicityCompatibility.no_unshifted_bound_for_up]], [[YMEP.HelicityCompatibility.bound_with_binding]], [[YMEP.HelicityCompatibility.mass_from_binding]].

**Quantitative discrete-to-continuum energy comparison.** Affine interpolation gives a direct comparison for the full pinned action (finite-element construction: Süli, ref. 88). On a cell of width $h>0$ and endpoints $a,b$, put $u(t)=a+(b-a)t$, $0\le t\le1$. The discrete and interpolated continuum cell energies are
$$E_h=\frac{g(b-a)^2}{2h}+Kh(1-\cos a),\qquad E[u]=h\int_0^1\left[\frac g2\left(\frac{b-a}{h}\right)^2+K(1-\cos u(t))\right]dt.$$
The elastic terms agree exactly. The cosine potential is globally Lipschitz with constant one, so, for $K\ge0$,
$$|E[u]-E_h|\le\frac{Kh}{2}|b-a|,\qquad |E[I_hu]-E_h[u]|\le\frac K2h_{\max}\sum_i|u_{i+1}-u_i|.$$
The second inequality sums over a nonuniform mesh, with $I_hu$ its affine interpolant. Weighted Cauchy–Schwarz gives $V_h^2\le L_hG_h$, where $V_h=\sum_i|u_{i+1}-u_i|$, $L_h=\sum_i h_i$ and $G_h=\sum_i(u_{i+1}-u_i)^2/h_i$. The nonnegative cosine substrate implies $gG_h/2\le E_h$. Thus $g>0$, $L_h\le L$ and $E_h\le B$ provide the variation bound directly:
$$V_h\le\sqrt{2LB/g},\qquad |E[I_hu]-E_h[u]|\le\frac K2h_{\max}\sqrt{2LB/g}.$$
A uniformly energy-bounded family therefore has vanishing discrepancy as $h_{\max}\to0$, without linearizing the potential or independently assuming bounded variation (finite-element variation structure: ref. 96).

> **Formal verification:** [[YMEP.LatticeContinuum.potential_lipschitz]], [[YMEP.LatticeContinuum.cell_elastic_exact]], [[YMEP.LatticeContinuum.potential_cell_error]], [[YMEP.LatticeContinuum.cell_error]], [[YMEP.LatticeContinuum.chain_error]], [[YMEP.LatticeContinuum.energy_convergence]], [[YMEP.LatticeCoercivity.variation_sq_bound]], [[YMEP.LatticeCoercivity.elastic_le_energy]], [[YMEP.LatticeCoercivity.variation_energy_bound]], [[YMEP.LatticeCoercivity.chain_error_energy_bound]], [[YMEP.LatticeCoercivity.energy_convergence]].

**Topological lower bound and recovery of the minimizing energy.** For the normalized substrate $K=1$, a discrete Bogomolny comparison strengthens this consistency estimate. Use the factorization of Speight–Ward (ref. 99) with the local stiffness restored:
$$\widehat e_h(a,b)=\frac{8g}{h}\sin^2\frac{b-a}{4}+h\left(1-\cos\frac{a+b}{2}\right)
=C_g(a,b)+\frac h2\left[\frac{4\sqrt g}{h}\sin\frac{b-a}{4}-2\sin\frac{a+b}{4}\right]^2,$$
where $C_g(a,b)=4\sqrt g[\cos(a/2)-\cos(b/2)]$. This auxiliary cell differs from the original cell $e_h=g(b-a)^2/(2h)+h(1-\cos a)$. The two differences are explicitly controlled:
$$C_g(a,b)-\frac h2|b-a|\le e_h(a,b)\le\widehat e_h(a,b)+\frac{g(b-a)^4}{96h}+\frac h2|b-a|.$$
The lower bound telescopes on any connected chain. The energy-derived variation bound gives
$$E_h[u]\ge C_g(u_0,u_n)-\frac{h_{\max}}2\sqrt{2L_hB/g}\qquad(E_h[u]\le B).$$
For $0<h<2\sqrt g$, the explicit chain $v_i=4\arctan(t r_h^i)$, $r_h=(2\sqrt g+h)/(2\sqrt g-h)$ and $t\ge0$, makes the auxiliary square vanish. Its monotonicity and the same equation imply $|v_{i+1}-v_i|\le\pi h/\sqrt g$. Consequently, its energy in the original lattice satisfies
$$E_h[v]\le C_g(v_0,v_n)+\rho_g(h),\qquad
\rho_g(h)=2\pi\left[\frac h2+\frac{g(\pi/\sqrt g)^3h^2}{96}\right]\longrightarrow0.$$
For refinements with $h_j\to0$, $t_j\to0$ and $t_jr_{h_j}^{n_j}\to\infty$, these explicit endpoints approach $0,2\pi$ and their cost approaches $8\sqrt g$. Any chain with the same endpoints and original energy no greater than this competitor, including a minimizing chain, is squeezed to energy $8\sqrt g$ when $h_j\sqrt{L_j}\to0$. Its uniform energy bound follows from the competitor: for $h_j\le H$, take $B=8\sqrt g+\rho_g(H)$. This derives convergence of the minimizing energies under the stated endpoint and refinement conditions. The residual estimates below give profile convergence for centred near-minimal families; finite-chain minimizers with fixed endpoints exist by the compact-sublevel argument below. Full embedding admissibility remains a separate physical condition. The Yang–Mills scale matching of §4.2 and quark scheme matching of G.4 concern additional physical identifications.

> **Formal verification:** [[YMEP.LatticeBogomolny.auxiliary_completion]], [[YMEP.LatticeBogomolny.original_cell_lower]], [[YMEP.LatticeBogomolny.original_cell_upper]], [[YMEP.LatticeBogomolny.original_chain_lower_from_energy]], [[YMEP.LatticeBogomolny.recurrence_profile_bps]], [[YMEP.LatticeBogomolny.bps_increment_bound]], [[YMEP.LatticeBogomolny.explicit_recovery_upper]], [[YMEP.LatticeBogomolny.recurrence_endpoint_limit]], [[YMEP.LatticeBogomolny.minimizing_energy_convergence]], [[YMEP.LatticeBogomolny.energy_limit_lower]].

**The original action controls the kink profile.** The residual-stability structure of a posteriori ODE estimates (Estep, ref. 102) supplies a quantitative field comparison. Set $F(u)=2\sin(u/2)$ and $r_g(u,v)=\sqrt g\,v-F(u)$. The full periodic force is globally Lipschitz with constant one. For an admissible full-line wall, the exact action calibration gives
$$\int_{\mathbb R}r_g(u,u')^2dx=2\{E_g[u]-8\sqrt g\}.$$
Young's inequality and an exponential integrating factor compare it with the exact kink $\varphi_g(x)=4\arctan e^{x/\sqrt g}$:
$$|u(x)-\varphi_g(x)|^2\le e^{3|x|/\sqrt g}
\left[(u(0)-\pi)^2+\frac2{\sqrt g}(E_g[u]-8\sqrt g)\right].$$
Reflection preserves the action, so the estimate covers both sides without assuming a symmetric field. On every fixed $|x|\le R$, the same bound with $R$ in the exponent tends to zero when the centre tends to $\pi$ and the original action tends to its minimum. Centring fixes the translation mode; energy alone cannot distinguish translated kinks.

The actual affine lattice interpolant has a corresponding cell residual
$$D_h(a,b)=h\int_0^1r_g\left(a+(b-a)t,\frac{b-a}{h}\right)^2dt,\qquad
E_g[I_hu;\text{cell}]=C_g(a,b)+\tfrac12D_h(a,b).$$
These identities retain the original cosine potential. Summing them and using the proved quadrature error and energy coercivity gives
$$D_h\le2\{E_h[u]-C_g(u_0,u_n)\}+h_{\max}\sqrt{2L_hB/g}.$$
The cell stability estimate also sums to a nodal profile bound, with $x_i=\sum_{k<i}h_k$:
$$|u_i-\varphi_g(x_i)|^2\le e^{3x_i/\sqrt g}
\left[(u_0-\pi)^2+\frac1{\sqrt g}\sum_{k<i}D_{h_k}\right].$$
For uniform-mesh chains with the same endpoints and no greater original energy than the explicit recovery competitor above, $D_h\le2\rho_g(h)+h\sqrt{2L_hB/g}$. Thus the residual vanishes under the stated refinement condition, and centred near-minimal chains converge at arbitrary nodes in any fixed physical window covered by the mesh. Monotonicity of the approximate chain is not assumed. The kink's Lipschitz constant $2/\sqrt g$ gives the affine-field estimate
$$|a+(b-a)t-\varphi_g(s+ht)|\le
|a-\varphi_g(s)|+|b-\varphi_g(s+h)|+2h/\sqrt g,\qquad0\le t\le1.$$
Consequently the nodal limits extend to the interpolated fields as the mesh shrinks. These are profile-convergence results for the specified centred boundary class. They preserve the distinction from the physical Yang–Mills and quark scheme matching.

> **Formal verification:** [[YMEP.KinkResidual.wall_residual_integrable]], [[YMEP.KinkResidual.wall_residual_integral]], [[YMEP.KinkResidual.error_differential_bound]], [[YMEP.KinkResidual.finite_profile_bound]], [[YMEP.KinkResidual.wall_profile_bound_abs]], [[YMEP.KinkResidual.compact_profile_convergence]], [[YMEP.LatticeResidual.cell_residual_identity]], [[YMEP.LatticeResidual.chain_residual_identity]], [[YMEP.LatticeResidual.chain_defect_coercive_bound]], [[YMEP.LatticeResidual.cell_profile_bound]], [[YMEP.LatticeResidual.nodal_profile_bound]], [[YMEP.LatticeResidual.recovery_defect_bound]], [[YMEP.LatticeResidual.compact_lattice_profile_convergence]], [[YMEP.LatticeResidual.kink_profile_lipschitz]], [[YMEP.LatticeResidual.affine_profile_bound]], [[YMEP.LatticeResidual.affine_profile_convergence]].

**Original-chain minimizers and energy-selected centring.** The direct method (Schmidt, ref. 105), applied to the fixed-endpoint finite action (Garibaldi et al., ref. 106), establishes actual minimizing configurations. For $n\ge1$, $g>0$, $K\ge0$ and positive nonuniform widths, retain the original action $E_h$ on all $n+1$ real nodes with arbitrary endpoints $u_0=a,u_n=b$. Its continuity and the proved variation bound give, on $E_h\le B$,
$$V\le\sqrt{2L_hB/g},\qquad |u_i|\le|a|+n\sqrt{2L_hB/g}.$$
Thus each anchored sublevel is a closed subset of a derived compact box. Minimization on the sublevel of any endpoint competitor gives a global minimum on the entire real endpoint class. No monotonicity or imposed phase interval is needed. The finite-node action equals the chain action used above. Actual minimizers therefore supply the recovery comparison, and a family with the explicit recovery endpoints has minimizing energy tending to $8\sqrt g$ under the preceding refinement conditions.

The original energy also supplies the centre. Every nonnegative elastic cell is bounded by $E_h$, so, if $E_h\le B$,
$$|u_{i+1}-u_i|\le\sqrt{2h_{\max}B/g}.$$
For endpoints straddling $\pi$, the first crossing chooses an actual node $k$ with
$$u_k<\pi\le u_{k+1},\qquad |u_k-\pi|\le\sqrt{2h_{\max}B/g}.$$
This works for nonmonotone chains. On a uniform mesh, the actual affine-cell defect obeys $D_h(2\pi-b,2\pi-a)=D_h(a,b)$. Reflecting and reindexing the residual on the left of the selected centre, while retaining the original action, gives the same subchain bound as on the right. Thus, for every $0\le i\le n$ and $x_i=(i-k)h$,
$$|u_i-\varphi_g(x_i)|^2\le e^{3|x_i|/\sqrt g}\varepsilon_h,\qquad
\varepsilon_h=\frac{2hB}{g}+\frac{2\rho_g(h)+h\sqrt{2L_hB/g}}{\sqrt g},\qquad B=8\sqrt g+\rho_g(H).$$
The recovery/refinement conditions make $\varepsilon_h\to0$. The explicit recovery endpoints tend to $0,2\pi$. Since $0<\varphi_g(x)<2\pi$ at every finite $x$ and the profile is increasing, the bound forces both endpoint distances to diverge:
$$k_jh_j\longrightarrow\infty,\qquad(n_j-k_j)h_j\longrightarrow\infty.$$
Every fixed centred window is therefore eventually covered by the actual chain.

For the actual affine field $I_hu$, use $i=\lfloor x/h+k\rfloor$ and $t=x/h+k-i$. On the finite-chain interior this is a genuine cell with $0\le t\le1$. The two endpoint bounds and the kink Lipschitz estimate give, for $|x|\le R$, $h\le H$ and a covered window,
$$|I_hu(x)-\varphi_g(x)|\le2\sqrt{e^{3(R+H)/\sqrt g}\varepsilon_h}+\frac{2h}{\sqrt g}\longrightarrow0.$$
This proves compact uniform convergence of the entire centred scalar profile, including both halves and the interpolated fields, for the stated recovery endpoint and refinement class. Actual original-chain minimizers supply the comparison by attainment. Energy, profile, centre and domain-coverage limits are derived. Physical embedding and Yang–Mills/scheme matching retain their separate requirements.

> **Formal verification:** [[YMEP.LatticeAdmissibility.energy_continuous]], [[YMEP.LatticeAdmissibility.displacement_bound]], [[YMEP.LatticeAdmissibility.sublevel_node_bound]], [[YMEP.LatticeAdmissibility.sublevel_compact]], [[YMEP.LatticeAdmissibility.attained_from_competitor]], [[YMEP.LatticeAdmissibility.attained_minimum]], [[YMEP.LatticeAdmissibility.energy_ofNodes]], [[YMEP.LatticeAdmissibility.attained_chain_minimum]], [[YMEP.LatticeAdmissibility.exists_minimizing_energy_limit]], [[YMEP.LatticeAdmissibility.increment_bound]], [[YMEP.LatticeAdmissibility.first_crossing]], [[YMEP.LatticeAdmissibility.energy_selected_centre]], [[YMEP.LatticeAdmissibility.shifted_defect_le]], [[YMEP.LatticeAdmissibility.centred_profile_bound]], [[YMEP.LatticeAdmissibility.exists_centred_profile_bound]], [[YMEP.LatticeAdmissibility.selected_centre_convergence]], [[YMEP.LatticeAdmissibility.centred_recovery_profile_convergence]].

> **Formal verification:** [[YMEP.LatticeTwoSided.force_reflection]], [[YMEP.LatticeTwoSided.cellDefect_reflection]], [[YMEP.LatticeTwoSided.reversed_defect]], [[YMEP.LatticeTwoSided.left_profile_bound]], [[YMEP.LatticeTwoSided.two_sided_profile_bound]], [[YMEP.LatticeTwoSided.exists_selected_bound]], [[YMEP.LatticeTwoSided.compact_profile_bound]], [[YMEP.LatticeTwoSided.compact_profile_convergence]], [[YMEP.LatticeTwoSided.compact_affine_convergence]], [[YMEP.LatticeTwoSided.profile_pos]], [[YMEP.LatticeTwoSided.profile_lt_two_pi]], [[YMEP.LatticeTwoSided.profile_monotone]], [[YMEP.LatticeTwoSided.vacuum_endpoints_force_coverage]], [[YMEP.LatticeTwoSided.selected_recovery_control]], [[YMEP.LatticeTwoSided.interpolant_cell]], [[YMEP.LatticeTwoSided.interpolant_compact_bound]], [[YMEP.LatticeTwoSided.full_compact_interpolant_convergence]], [[YMEP.LatticeTwoSided.recovery_endpoint_limits]], [[YMEP.LatticeTwoSided.recovery_full_matching]].

**Original-chain fluctuation matching.** Differentiate the original finite action along $u_i+\tau v_i$, with $v_0=v_n=0$. Its second variation and the corresponding interior difference operator are
$$Q_h[u;v]=\sum_{i<n}\left[\frac gh(v_{i+1}-v_i)^2+h\cos(u_i)v_i^2\right]
=\sum_{i=1}^{n-1}hv_i(\mathcal H_h[u]v)_i,\qquad
(\mathcal H_h[u]v)_i=-\frac g{h^2}(v_{i+1}-2v_i+v_{i-1})+\cos(u_i)v_i.$$
Finite-difference integration by parts proves the equality with its endpoint terms retained before imposing the zero boundary values. Actual global minimizers are stationary along this original fixed-endpoint class.

The finite-element consistency structure (Süli, ref. 88; Connors, ref. 108) compares this Hessian with the continuum kink form on the same affine perturbation $I_hv$. With $x_i=(i-k)h$, let $\eta$ bound $|u_i-\varphi_g(x_i)|$ wherever $v_i\ne0$, and define
$$\mathcal N_h[v]=\sum_{i<n}\left[\frac gh(v_{i+1}-v_i)^2+hv_i^2\right],\qquad
Q_g[I_hv]=\sum_{i<n}h\int_0^1\left[g\left(\frac{v_{i+1}-v_i}{h}\right)^2+
\cos\varphi_g(x_i+ht)\{v_i+(v_{i+1}-v_i)t\}^2\right]dt.$$
Exact elastic matching, the kink Lipschitz bound and Young's inequality scaled by $\sqrt g$ give
$$|Q_h[u;v]-Q_g[I_hv]|\le\left(\eta+\frac{3h}{\sqrt g}+\frac{h^2}{g}\right)\mathcal N_h[v].$$
For variations supported at nodes in $|x_i|\le R$, the selected-profile estimate supplies $\eta\le\sqrt{e^{3R/\sqrt g}\varepsilon_h}\to0$. Thus the forms agree in the limit for every varying test family with bounded $\mathcal N_h$, on the already derived expanding domains. The mesh factors are dimensionless. Restoring $\kappa=1/\sqrt g$ identifies the physical continuum expression exactly as $-g\partial_x^2+\cos\varphi_g=gA^\dagger A$ in the Darboux factorization below. This is quadratic-form matching; spectral convergence and the normal/internal-family field identification require their corresponding domain and physical maps.

> **Formal verification:** [[YMEP.LatticeHessian.cell_first]], [[YMEP.LatticeHessian.cell_second]], [[YMEP.LatticeHessian.chain_first]], [[YMEP.LatticeHessian.chain_second]], [[YMEP.LatticeHessian.perturbation_endpoints]], [[YMEP.LatticeHessian.summation_by_parts]], [[YMEP.LatticeHessian.chainForm_operator]], [[YMEP.LatticeHessian.referenceCell_nonneg]], [[YMEP.LatticeHessian.referenceNorm_nonneg]], [[YMEP.LatticeHessian.kink_coefficient_bound]], [[YMEP.LatticeHessian.affine_square_error]], [[YMEP.LatticeHessian.scaled_young]], [[YMEP.LatticeHessian.potential_form_error]], [[YMEP.LatticeHessian.continuumCell_split]], [[YMEP.LatticeHessian.cell_form_error]], [[YMEP.LatticeHessian.chain_form_error]], [[YMEP.LatticeHessian.compact_chain_form_error]], [[YMEP.LatticeHessian.errorFactor_nonneg]], [[YMEP.LatticeHessian.compact_form_convergence]], [[YMEP.LatticeHessian.physical_potential]], [[YMEP.LatticeHessian.physical_factor]], [[YMEP.LatticeHessian.stationary_at_minimum]], [[YMEP.LatticeHessian.continuumCell_darboux]], [[YMEP.LatticeHessian.recovery_hessian_matching]].

**Complex modes derived from the strand Hessian.** The second variation of the original density at phase $\varphi$ and slope $v$, in the perturbation direction $(\eta,\eta')$, is $g\eta'^2+\cos\varphi\,\eta^2$. In width-normalized coordinates, the kink therefore gives
$$H_K=-\partial_x^2+1-2\operatorname{sech}^2x=A^\dagger A,\qquad A=\partial_x+\tanh x,\qquad AA^\dagger=-\partial_x^2+1.$$
This is the Darboux factorization used in soliton stability (Lührmann–Schlag, ref. 93) and optical mode conversion (Miri et al., ref. 94). Restoring a local inverse length $\kappa>0$ gives $A=\partial_x+\kappa\tanh(\kappa x)$ and free threshold $\kappa^2$. For the original action, $\kappa=1/\sqrt g$ after dividing its Hessian by $g$. The complex field map and its inverse on each continuum mode are explicit:
$$f_k(x)=A^\dagger e^{ikx}=[\kappa\tanh(\kappa x)-ik]e^{ikx},\quad H_Kf_k=(k^2+\kappa^2)f_k,\quad Af_k=(k^2+\kappa^2)e^{ikx}.$$
The envelopes at $-\infty$ and $+\infty$ are $-\kappa-ik$ and $\kappa-ik$. Thus the inverse oriented transmission is exactly the Cayley connection already used in §2:
$$T^{-1}(k)=\left(\frac{\kappa-ik}{-\kappa-ik}\right)^{-1}=\frac{k-i\kappa}{k+i\kappa}=e^{-2i\arctan(\kappa/k)},\qquad k>0.$$
The sign and direction are part of the identity. The quadratic action also carries an endpoint term. With $W=\kappa\tanh(\kappa x)$ and $V=\kappa^2\cos\varphi(\kappa x)$,
$$\int_a^b(\eta'+W\eta)^2dx=\int_a^b(\eta'^2+V\eta^2)dx+[W\eta^2]_a^b.$$
These results derive complex scattering modes from the real strand action at the level of its Hessian. The continuum threshold is retained; the transformation also retains the exceptional translation mode $\operatorname{sech}(\kappa x)$ in its kernel.

> **Formal verification:** [[YMEP.KinkDarboux.density_first]], [[YMEP.KinkDarboux.density_second]], [[YMEP.KinkDarboux.factor_kink]], [[YMEP.KinkDarboux.factor_free]], [[YMEP.KinkDarboux.jost_from_plane]], [[YMEP.KinkDarboux.jost_eigenvalue]], [[YMEP.KinkDarboux.jost_inverse]], [[YMEP.KinkDarboux.envelope_atBot]], [[YMEP.KinkDarboux.envelope_atTop]], [[YMEP.KinkDarboux.inverse_transmission_phase]], [[YMEP.KinkDarboux.inverse_transmission_unitary]], [[YMEP.KinkDarboux.zero_mode]], [[YMEP.KinkDarboux.action_boundary]].

**Kernel projection and the framing kinetic action.** The exceptional mode supplies a distinct massless reduction, as in collective-coordinate theories of defects (Blanco-Pillado et al., ref. 95). Put $\chi=\operatorname{sech}x$. The exact quadratic-form identities are
$$\int_{\mathbb R}\chi^2dx=2,\qquad\int_{\mathbb R}[\chi'^2+\cos\varphi\,\chi^2]dx=0,$$
$$\int_{\mathbb R}\{(a^2+b^2)[\chi'^2+\cos\varphi\,\chi^2]+(p+r)\chi^2\}dx=2(p+r).$$
Here $a,b$ are two real kernel amplitudes and $p,r$ are their tangential kinetic terms. The cosine contribution cancels in the integrated transverse form. Combining the two components into $z=a+ib$ and differentiating a rotating oriented normal frame gives $D_sz=z'+i\omega z$, where $\omega$ is the frame's angular derivative, and
$$|D_sz|^2=(a'-\omega b)^2+(b'+\omega a)^2.$$
For the physical translation profile $\varphi_g'=2\chi(x/\sqrt g)/\sqrt g$, the coefficient is computed from the same strand action:
$$\int_{\mathbb R}\frac g2(\varphi_g')^2dx=4\sqrt g=\frac{\varepsilon_k}{2}.$$
Consequently a two-component kernel field on a Euclidean two-dimensional base, with tangential stiffness $g$, has the covariant Dirichlet action with this coefficient. On the disk class of §2, with the normalized angular measure $d\theta/(2\pi)$, its single-mode minimum is $4\sqrt g\,|N+\delta|a_0^2$ for boundary amplitude $a_0$. The unaveraged integral carries an additional factor $2\pi$. At the same nonzero amplitude in the unit sector, the ratio of costs is exactly $|N+\delta|$; both the coefficient and amplitude cancel. This derives the quadratic kernel sector and its normalization. Identifying that base and pair of modes with the strand's physical framing, establishing the same amplitude and normalization across sectors for calibration to $m_0$, and controlling higher variations are the remaining matching steps. The real nonlinear trace $a$ above and the framing spectral index $q$ are different coordinates: setting $a=2\pi q$ gives $B_g/(8\sqrt g)=1/4$ at $q=1/3$, whereas the unit-amplitude framing extension costs $1/3$. The field reduction, rather than that coordinate substitution, supplies the connection between the actions.

> **Formal verification:** [[YMEP.KinkZeroMode.kernel_sq_integral]], [[YMEP.KinkZeroMode.transverse_integral]], [[YMEP.KinkZeroMode.two_component_projection]], [[YMEP.KinkZeroMode.covariant_pair]], [[YMEP.KinkZeroMode.rotating_frame_derivative]], [[YMEP.KinkZeroMode.rotating_frame_kinetic]], [[YMEP.KinkZeroMode.physical_translation_kinetic]], [[YMEP.KinkZeroMode.projected_boundary_cost]], [[YMEP.KinkZeroMode.relative_boundary_cost]], [[YMEP.NonlinearConnection.coordinate_map_obligation]].

**The normal connection from the strand frame.** A moving orthonormal frame supplies a geometric connection, as in constrained waveguides (Mitchell, ref. 100; Schuster–Jaffe, ref. 101). With $A_{AB}=\langle e_A,e_B'\rangle$, differentiation of orthonormality gives $A_{AB}=-A_{BA}$. Directly differentiating a normal section $X=\sum_i a_i n_i$ gives its full ambient kinetic norm:
$$\|X'\|^2=\sum_{\alpha\text{ tangent}}\left(\sum_i A_{\alpha i}a_i\right)^2
+\sum_{i\text{ normal}}\left(a_i'+\sum_j A_{ij}a_j\right)^2.$$
The second term is the normal-covariant kinetic norm; the first retains all tangent shape components. The proof applies to arbitrary finite tangent and normal ranks, including the four-plus-seven decomposition of the older embedding notes. In an oriented normal plane, $\omega=\langle n_2,n_1'\rangle$ gives exactly $|z'+i\omega z|^2$ for $z=a+ib$. For a curve, the full norm also contains $(A_{01}a+A_{02}b)^2$. Rotating the actual normal frame by $\theta(s)$ derives $\omega\mapsto\omega+\theta'$ and $z\mapsto e^{-i\theta}z$; the projected kinetic norm is invariant. This derives the connection in the two-component kinetic term above while retaining the distinction between the projected action and full embedding dynamics. In higher normal rank, choosing an invariant complex mode plane remains part of the physical mode matching. The classical shape square here is distinct from the effective quantum curvature potentials in the cited confinement reductions.

> **Formal verification:** [[YMEP.GeometricNormalConnection.connection_skew]], [[YMEP.GeometricNormalConnection.section_hasDeriv]], [[YMEP.GeometricNormalConnection.velocity_component]], [[YMEP.GeometricNormalConnection.ambient_bundle_split]], [[YMEP.GeometricNormalConnection.geometric_complex_split]], [[YMEP.GeometricNormalConnection.rotated_frame_connection]], [[YMEP.GeometricNormalConnection.rotated_first_normal_hasDeriv]].

**Holonomy of a varying normal connection.** For a continuous real $\omega(s)$ on a circle of length $L>0$, put $\Theta(s)=\int_0^s\omega(t)dt$. The explicit field $z_k(s)=\exp\{i[ks-\Theta(s)]\}$ satisfies $(-i\partial_s+\omega)z_k=kz_k$. An integrating factor proves that every differentiable eigenfield is $z(0)z_k$. For nonzero amplitude, periodic endpoint values are equivalent to
$$k_N=\frac{2\pi N+\Theta(L)}L,\qquad
\frac L{2\pi}k_N=N+\delta[\omega],\qquad
\delta[\omega]=\frac1{2\pi}\oint\omega\,ds.$$
Thus the connection need not be constant: the periodic frame gauge $\theta(s)=\Theta(L)s/L-\Theta(s)$ replaces it by its derived mean. Parallel transport has phase $e^{-i\Theta(L)}$; the positive boundary phase after removing the connection is its inverse $e^{i\Theta(L)}$. A frame change with $\theta(L)-\theta(0)=2\pi m$ changes $\delta$ by the integer $m$, leaving the spectral holonomy and the index $N+\delta$ invariant after $N\mapsto N-m$. The formulas derive the geometric connection and its spectral normalization. Evaluating the manuscript's state-dependent slips from the strand's microscopic geometry and vertex couplings is the remaining connection-matching step.

> **Formal verification:** [[YMEP.NormalConnectionHolonomy.primitive_hasDeriv]], [[YMEP.NormalConnectionHolonomy.mode_equation]], [[YMEP.NormalConnectionHolonomy.eigenfield_solution]], [[YMEP.NormalConnectionHolonomy.eigenfield_spectrum]], [[YMEP.NormalConnectionHolonomy.boundary_iff]], [[YMEP.NormalConnectionHolonomy.dimensionless_index]], [[YMEP.NormalConnectionHolonomy.normalized_mode_equation]], [[YMEP.NormalConnectionHolonomy.averageGauge_endpoint]], [[YMEP.NormalConnectionHolonomy.gauge_kinetic_invariant]], [[YMEP.NormalConnectionHolonomy.parallel_spectral_inverse]], [[YMEP.NormalConnectionHolonomy.shift_gauge_winding]], [[YMEP.NormalConnectionHolonomy.spectral_phase_gauge]].

**Controlled constant-gradient correction.** In the constant-gradient class, the original density is $g(1+p^2)\varphi'^2/2+1-\cos\varphi$. Its attained minimum, with the width optimized, is
$$T_g(p)=8\sqrt g\sqrt{1+p^2},\qquad 0\le8\sqrt g(1+p^2/2)-T_g(p)\le\sqrt g\,p^4.$$
This derives the square-root structure of the constant-gradient defect action (ref. 95) and bounds its quadratic approximation using the actual cosine potential. The result applies to that gradient class; curvature corrections for a curved knot require their own terms.

> **Formal verification:** [[YMEP.KinkVariational.tilted_density]], [[YMEP.KinkVariational.tilted_attained_minimum]], [[YMEP.KinkVariational.sqrt_remainder]], [[YMEP.KinkVariational.tilted_quadratic_error]].

**A common nonlinear phase and framing action.** Twisted sigma models supply a nonlinear lift of the strand density (Scherk–Schwarz reduction: Nitta, ref. 97). Retain the round target metric in stereographic amplitude $u$:
$$\mathcal D_\kappa(u,v)=\frac{4(v^2+\kappa^2u^2)}{(1+u^2)^2},\qquad \varphi=4\arctan u,\qquad \varphi'=\frac{4u'}{1+u^2}.$$
The exact scalar reduction, in the local strand normalization, is
$$2g\mathcal D_{q/\sqrt g}(u,u')=\frac g2\varphi'^2+q^2(1-\cos\varphi)\equiv\mathcal J_{g,q}(\varphi,\varphi').$$
Its unit angular sector $q=1$ is exactly the supplied pinned action; the higher-sector periodic term is induced by the angular gradient. For $U=u(x)e^{iN\theta}$ and the connection $D_\theta=-i\partial_\theta+\delta$, the nonlinear covariant field density
$$\frac{4(\|\partial_xU\|^2+g^{-1}\|D_\theta U\|^2)}{(1+\|U\|^2)^2}$$
reduces to $\mathcal D_{(N+\delta)/\sqrt g}$. The angular average is normalized as in §2. The corresponding unit normal coefficient field is $n=(\sin(\varphi/2)\cos\chi,\sin(\varphi/2)\sin\chi,\cos(\varphi/2))$. Its round metric is verified directly. Constructing this field in a local orthonormal normal triple preserves unit norm and tangent orthogonality, retaining the constraint required to interpret a sigma field geometrically (Capovilla–Guven, ref. 98). Equality with a full embedding bending action additionally requires its shape and curvature terms.

The nonlinear radial minimum is also exact. At boundary amplitude $a$ and vanishing core primitive,
$$\mathcal E_\kappa[u]=\frac{4|\kappa|a^2}{1+a^2}+\int_0^\infty\frac{4(u'+|\kappa|u)^2}{(1+u^2)^2}dx.$$
The profile $u=a e^{-|\kappa|x}$ attains it. Unit boundary modulus gives the scaled half-line cost $4\sqrt g\,|q|$. On the full-line phase class with endpoints $0,2\pi$ and $q\ne0$,
$$\min\mathcal J_{g,q}=8\sqrt g\,|q|,\qquad\varphi_q(x)=4\arctan\exp(|q|x/\sqrt g).$$
The polar profile crosses between the two poles once; the framed winding is the azimuthal label $N$. The zero-index constant-field class has zero action and is distinct from the north-to-south wall class. Calibration by the actual unit-sector cost gives
$$m_0\frac{\mathcal J_{g,N+\delta}[\varphi_{N+\delta}]}{\mathcal J_{g,1}[\varphi_1]}=m_0|N+\delta|.$$
Within the isotropic two-derivative round-normal class, the supplied unit-sector density fixes the kinetic coefficient and angular normalization: if $A[\varphi'^2/4+\kappa^2\sin^2(\varphi/2)]=\mathcal E_g(\varphi,\varphi')$ for all phases and slopes, then $A=2g$ and $A\kappa^2=2$. Tangent-plane rotational invariance fixes a symmetric quadratic metric to a scalar multiple of the identity. The common action and its higher-sector reduction are therefore fixed within this class. Applying it to the physical strand requires that normal kinetic geometry and its admissible modes; microscopic sector connections remain to be matched.

> **Formal verification:** [[YMEP.WeightedFraming.energy_excess]], [[YMEP.WeightedFraming.attained_minimum]], [[YMEP.WeightedFraming.unit_reduction]], [[YMEP.WeightedFraming.scaled_unit_boundary]], [[YMEP.CovariantSigmaBridge.isotropic_quadratic_form]], [[YMEP.CovariantSigmaBridge.unit_restriction_parameters]], [[YMEP.CovariantSigmaBridge.all_sector_reduction_forced]], [[YMEP.CovariantSigmaBridge.normal_section_admissible]], [[YMEP.CovariantSigmaBridge.spherical_metric]], [[YMEP.CovariantSigmaBridge.joint_field_density]], [[YMEP.CovariantSigmaBridge.joint_attained_minimum]], [[YMEP.CovariantSigmaBridge.sector_energy]], [[YMEP.CovariantSigmaBridge.sector_relative_cost]], [[YMEP.CovariantSigmaBridge.calibrated_mass]].

**Finite-width action of the kink coordinates.** The collective-coordinate construction (Nitta, ref. 103; Eto, ref. 104) computes the kinetic normalization directly from this normal field. For $z=(x-X(s))/\sqrt g$, write $c=\operatorname{sech}z$ and $t=\tanh z$. At the actual kink, $n=(c\cos\chi(s),c\sin\chi(s),-t)$. Promote its position $X$ and azimuth $\chi$ along an additional longitudinal coordinate $s$. Direct differentiation with the normal-plane connection gives
$$D_sn=\partial_sn+\omega(-n_2,n_1,0),\qquad
|D_sn|^2=c^2\left[\frac{X'^2}{g}+(\chi'+\omega)^2\right].$$
Integrating the existing kinetic density $2g|D_sn|^2$ over its full transverse width yields
$$\int_{\mathbb R}2g|D_sn|^2dx=4\sqrt g\,X'^2+4g\sqrt g\,(\chi'+\omega)^2
=\frac T2\left[X'^2+g(\chi'+\omega)^2\right],\quad T=8\sqrt g.$$
This derives both coefficients in their physical coordinates. The inverse phase-frame transformation $\chi'\mapsto\chi'-w$, $\omega\mapsto\omega+w$ preserves the action. The actual connection eigenmode above has integrated angular kinetic cost $4g\sqrt g\,k_N^2$. These are exact identities on the promoted-profile family; as a theory after eliminating other modes, they give the two-derivative moduli approximation. The coordinate $s$ is distinct from the equivariant coordinate that generated the original potential. Other normal components and tangent shape terms retain the preceding geometric decomposition.

For a constant additional internal gradient $k$, keep the original cosine and permit the transverse width to relax. The density and its attained minimum are
$$\frac g2\varphi_x^2+(1+gk^2)(1-\cos\varphi)=\mathcal J_{g,\sqrt{1+gk^2}},\qquad
E_{\min}(k)=T\sqrt{1+gk^2},$$
$$0\le T+4g\sqrt g\,k^2-E_{\min}(k)\le g^2\sqrt g\,k^4.$$
Thus the finite-gradient calculation recovers the same angular coefficient with a controlled remainder. The action/source map to the cyclic Green response of §7.1 remains to be derived: a field-coordinate rescaling changes source charge and stiffness together and preserves their squared-charge-to-stiffness ratio. The physical family operator is a separate matching target from this modulus metric.

> **Formal verification:** [[YMEP.KinkModuli.wall_normal_identification]], [[YMEP.KinkModuli.wall_normal_unit]], [[YMEP.KinkModuli.normal_component_derivatives]], [[YMEP.KinkModuli.covariant_velocity_norm]], [[YMEP.KinkModuli.radial_sq_integral]], [[YMEP.KinkModuli.integrated_kinetic]], [[YMEP.KinkModuli.tension_normalized_kinetic]], [[YMEP.KinkModuli.gauge_kinetic]], [[YMEP.KinkModuli.phase_translation_ratio]], [[YMEP.KinkModuli.integrated_mode_kinetic]], [[YMEP.KinkModuli.gradient_density]], [[YMEP.KinkModuli.relaxed_gradient_minimum]], [[YMEP.KinkModuli.gradient_quadratic_error]], [[YMEP.KinkModuli.charge_stiffness_rescaling]].

**Charged endpoints of the actual normal profile.** The endpoint and parallel-transporter construction (Makeenko, ref. 107) now applies directly to this profile. At every finite transverse coordinate, $r=\operatorname{sech}((x-X)/\sqrt g)>0$ and
$$\frac{n_1+in_2}{r}=e^{i\chi}.$$
Thus its unit normal-frame charge follows from $\chi\mapsto\chi-\theta$. On an oriented longitudinal interval $[a,b]$, the neutral endpoint observable is
$$\mathcal O_{ab}=e^{-i\chi(b)}\exp\!\left(-i\int_a^b\omega\,ds\right)e^{i\chi(a)}
=\exp\!\left(-i\int_a^b(\chi'+\omega)\,ds\right).$$
The connection integral changes by $\theta(b)-\theta(a)$, so the endpoint factors cancel it exactly. Consecutive links compose, $\mathcal O_{ab}\mathcal O_{bc}=\mathcal O_{ac}$. The same covariant velocity has the derived kinetic coefficient $4g\sqrt g$ above. For the actual connection eigenmode $\chi_k(s)=ks-\Theta(s)$, the lifted link angle is $-k(b-a)$. This derives an endpoint operator within the promoted-profile class on its existing longitudinal base. Matching that base and operator to the separate internal family cycle, and deriving its response measure and microscopic connection, remain the next physical identifications.

> **Formal verification:** [[YMEP.NormalEndpoint.phase_norm]], [[YMEP.NormalEndpoint.phase_add]], [[YMEP.NormalEndpoint.radial_positive]], [[YMEP.NormalEndpoint.wall_complex]], [[YMEP.NormalEndpoint.wall_unit_phase]], [[YMEP.NormalEndpoint.phase_frame_change]], [[YMEP.NormalEndpoint.link_endpoints]], [[YMEP.NormalEndpoint.link_norm]], [[YMEP.NormalEndpoint.angle_frame_change]], [[YMEP.NormalEndpoint.link_frame_change]], [[YMEP.NormalEndpoint.link_concat]], [[YMEP.NormalEndpoint.strand_angle_velocity]], [[YMEP.NormalEndpoint.strand_link_frame_change]], [[YMEP.NormalEndpoint.strand_link_concat]], [[YMEP.NormalEndpoint.endpoint_kinetic_coefficient]], [[YMEP.NormalEndpoint.mode_phase]], [[YMEP.NormalEndpoint.mode_angle_hasDeriv]], [[YMEP.NormalEndpoint.mode_strand_angle]], [[YMEP.NormalEndpoint.mode_strand_link]].

**Connection and profile on the actual companion mesh.** The companion construction supplies an actual unit tangent $T_i$ on each basal edge, a vertical Bishop normal $Z$, and $H_i=T_i\times Z$. Its material normal and oriented second normal are
$$N_i(t)=\cos(r_it)Z+\sin(r_it)H_i,\qquad B_i=T_i\times N_i,\qquad
r_i=\begin{cases}2\pi n&i=0,\\0&i\ne0,\end{cases}\quad n\in\mathbb Z.$$
Direct differentiation proves $N_i'=r_iB_i$, $B_i'=-r_iN_i$. For physical edge length $\ell>0$ and $s=\ell t$, the actual connection in the preceding convention is $\omega_i=\langle B_i,\partial_sN_i\rangle=r_i/\ell$. At each polygonal vertex, parallel transport is the rotation taking $T_i$ to $T_{i+1}$ about the vertical axis (Bergou et al., ref. 86). The actual site coordinates give cosine $1/2$ and sine $\sqrt3/2$. This rotation preserves the Euclidean metric and maps the entire material normal pair across the vertex. Its complex coefficients acquire no additional vertex phase. Consequently,
$$\sum_{i=0}^5\int_0^\ell\omega_i(s)ds=2\pi n,\qquad
\exp\left[-i\sum_{i=0}^5\int_0^\ell\omega_i(s)ds\right]=1.$$
The lifted framing increment and its phase holonomy are distinct. Derivatives are taken on open edges; the vertices use the proved transport maps.

The finite-width profile also has an explicit adapted-frame map. Put $\rho=\operatorname{sech}((x-X)/\sqrt g)$ and $\tau=\tanh((x-X)/\sqrt g)$. Its actual vector is $U=\rho N_i-\tau T_i$, so $\|U\|^2=1$, $T_i\cdot U=-\tau$, and its normal-plane projection is $\rho N_i$. The tangent component is retained away from the kink centre. Normalizing the nonzero projected Bishop coordinates gives $e^{ir_it}$, exactly the phase of the preceding endpoint profile at $\chi=r_it$. The full vector obeys the corresponding transported vertex gluing. At fixed $X$, its actual open-edge derivative has $\|U_s\|^2=\rho^2(r_i/\ell)^2$, giving, in the existing normal kinetic class,
$$\int_{\mathbb R}2g\|U_s\|^2dx=4g\sqrt g\,(r_i/\ell)^2.$$
This instantiates the geometric connection, phase projection and finite-width coefficient on the companion's actual frame. The integer framing remains explicit. Microscopic selection of the normal kinetic class and identification of this mesh base with the separate internal-family response remain physical matching requirements.

> **Formal verification:** [[YMEP.CompanionFrame.second_eq_cross]], [[YMEP.CompanionFrame.normal_rotation]], [[YMEP.CompanionFrame.second_unit]], [[YMEP.CompanionFrame.normal_second_orthogonal]], [[YMEP.CompanionFrame.normal_derivative_rate]], [[YMEP.CompanionFrame.second_hasDeriv]], [[YMEP.CompanionFrame.euclidean_inner]], [[YMEP.CompanionFrame.frame_orthonormal]], [[YMEP.CompanionFrame.toLp_hasDeriv]], [[YMEP.CompanionFrame.frame_hasDeriv]], [[YMEP.CompanionFrame.parameter_connection]], [[YMEP.CompanionFrame.physical_frame_hasDeriv]], [[YMEP.CompanionFrame.physical_connection]], [[YMEP.CompanionFrame.edge_increment]], [[YMEP.CompanionFrame.cycle_increment]], [[YMEP.CompanionFrame.normal_phase]], [[YMEP.CompanionFrame.physical_derivative_pair]], [[YMEP.CompanionFrame.section_hasDeriv]], [[YMEP.CompanionFrame.section_velocity]], [[YMEP.CompanionFrame.section_kinetic]], [[YMEP.CompanionFrame.finite_width_coefficient]], [[YMEP.CompanionFrame.corner_vertical]], [[YMEP.CompanionFrame.corner_tangent]], [[YMEP.CompanionFrame.corner_bishopSecond]], [[YMEP.CompanionFrame.corner_coefficients]], [[YMEP.CompanionFrame.second_at_zero]], [[YMEP.CompanionFrame.second_at_one]], [[YMEP.CompanionFrame.corner_frame_glues]], [[YMEP.CompanionFrame.corner_section_glues]], [[YMEP.CompanionFrame.cycle_phase_holonomy]], [[YMEP.CompanionFrame.corner_preserves_dot]], [[YMEP.CompanionFrame.actual_wall_identification]], [[YMEP.CompanionFrame.actual_wall_unit]], [[YMEP.CompanionFrame.wall_phase_matches_mesh]], [[YMEP.CompanionFrame.actual_wall_tangent]], [[YMEP.CompanionFrame.actual_wall_normal_projection]], [[YMEP.CompanionFrame.actual_wall_corner]], [[YMEP.CompanionFrame.actual_wall_hasDeriv]], [[YMEP.CompanionFrame.actual_wall_derivative_norm]], [[YMEP.CompanionFrame.actual_wall_integrated_kinetic]].

**Chosen braid/kink identification.** The specified diagram of the closure of $\sigma^N$ has $N$ crossings for positive $N$ (a diagram is a 4-regular graph whose vertices are the crossings: Kindermann et al. 2017), one kink per crossing; a train of $N$ kinks has total rise $2\pi N$. The kink charge is $\sum(\text{crossing signs})=N$, identified with the framed winding number of §2. This concerns the selected diagram and framing, not the minimal crossing number of an arbitrary knot.

> **Formal verification:** [[YMEP.FK.kink_hasDerivAt]], [[YMEP.FK.sin_half_kink]], [[YMEP.FK.cos_half_kink]], [[YMEP.FK.kink_sg]], [[YMEP.FK.bps_density]], [[YMEP.FK.kink_energy_g]], [[YMEP.FK.tail_upper]], [[YMEP.FK.tail_lower]], [[YMEP.FK.sinh_vs_cosh_inv_sq]], [[YMEP.FK.breather_slip_cancel]], [[YMEP.SlipTerms.crossingCount_torus]], [[YMEP.SlipTerms.knot_kink_charge]], [[YMEP.PNBridge.signSum_eq]]; Peierls–Nabarro profile: [[YMEP.StrandEq.pnBarrier0_pos]], [[YMEP.StrandEq.pnBarrier0_gt_exp]], [[YMEP.StrandEq.peierlsProfile_neg]], [[YMEP.StrandEq.peierlsProfile_mem]], [[YMEP.StrandEq.peierlsProfile_strictMono]], [[YMEP.StrandEq.deltaPN_eq_profile]].

### 6.2 Fundamental-cell LOCKED knots ($N\le N_c$): the Peierls–Nabarro slip $\delta_{PN}$

**Form.** A particle on a ring of angle $2\pi$ with a $\delta$-scatterer (Berger 2022; the periodic condition $\cos x+\beta\sin x=1$ is the Kronig–Penney band-edge condition, Johnston 2019) has the quantisation condition $\cot(\pi d)=2d/\kappa$, with $d=kR_0$ the dimensionless wavenumber (the winding quantum number, $k=2\pi N/L$) and $\kappa$ the dimensionless strength. In addition to its unshifted branch $x=2\pi n$, the periodic condition $\cos x+\beta\sin x=1$ has the shifted band-edge branch $x=2\pi n+2\arctan\beta$. On this band-edge branch, for $m$ identical scatterers on the ring (period $2\pi/m$), the quantum number obeys $d=mn+(m/\pi)\arctan(\kappa/2d)$. For a repulsive scatterer ($\kappa>0$) this shift is positive. The attractive case (a $\delta$-well, $\kappa\to-\kappa$, as in Berger 2022 and Johnston 2019) flips the sign. The model's negative slip is this attractive branch, consistent with $V_{\rm bind}<0$ in §2. The model realizes unit linking with two crossings, so $m=2$ and the coefficient is $2/\pi$; evaluating the phase at the bare reference $|\beta|=N_c/N$ (attractive sign, $\beta=-N_c/N$), with $N_c:=|\kappa|/2$, and applying the stated multiplier gives the prescribed correction for the fundamental-cell locked mode ($N\le N_c$, i.e. $N=5$)
$$\delta_{PN}(N)=-\frac2\pi\arctan\frac{N_c}{N}\,\bigl(1+\alpha(N_c+\pi)\bigr),\qquad N_c=10 .$$
The profile is the Nabarro disregistry $p_\ell(x)=\tfrac12+\tfrac1\pi\arctan(x/\ell)$ of width $\ell>0$, strictly increasing, and $\delta_{PN}<0$ for all $N>0$. At $N=N_c$, $\delta_{PN}$ equals $-\tfrac12(1+\alpha(N_c+\pi))$.

**Frozen phase prescription and comparison with implicit quantization.** The model evaluates the phase at the integer reference $N$, as in the author's original bare-winding approximation. Semiclassical scattering references (Dashen–Hasslacher–Neveu 1974; Rajaraman 1982) motivate comparing bare and dressed evaluations, but do not derive this particular strand prescription. The first iterate $q_1=N+\delta_{PN}(N)$ is therefore the specified mass rule, distinct from a root of the implicit comparison equation.

To quantify higher-order back-reaction on the negative-slip branch, put
$$a=\frac2\pi[1+\alpha(10+\pi)],\qquad F_N(q)=N-a\arctan(10/q),\qquad q>0.$$
The continuous representation $F_N(q)=N-a\pi/2+a\arctan(q/10)$ has Lipschitz constant $a/10<1/10$. The self-consistent eigenvalue condition $q_*=F_N(q_*)$ generates the Picard back-reaction series $q_{n+1}=F_N(q_n)$ starting from the bare winding $q_0=N$. Each successive correction contracts geometrically:
$$|q_{n+1}-q_n|\le\left(\frac a{10}\right)^n|N-q_1|.$$
For $N=5$, the positive interval $[5-a\pi/2,5]$ contains a unique root $q_*=F_5(q_*)$. The frozen physical prescription is the first iterate $q_1=F_5(5)=5+\delta_{PN}(5)$. The all-orders back-reaction shift is bounded by
$$|q_1-q_*|\le\frac{a/10}{1-a/10}|5-q_1|<\frac18,$$
and the resulting rest-mass deviation satisfies $|m(q_1)-m(q_*)|<m_0/8$, a mathematical comparison bound, not an assigned theoretical standard error. Direct evaluation gives $q_1\simeq4.2275745944$, $q_*\simeq4.1803483616$ and $m_0|q_1-q_*|\simeq0.02411$ MeV, below the up input uncertainty $0.07$ MeV. No nonperturbative theory width is specified here. Furthermore, for $N>a\pi/2$ so that the comparison root is positive, the distance between the frozen first iterate and the self-consistent root is bounded by $\frac{a^2}{(1-a/10)N}$, decaying as $\mathcal{O}(1/N)$ in the high-energy asymptotic regime. Thus the frozen and implicit prescriptions approach each other in this scalar comparison as $N$ grows. This does not identify the comparison operator with the full strand dynamics.

> **Formal verification:** [[YMEP.PhaseEvaluation.step_eq]], [[YMEP.PhaseEvaluation.step_distance]], [[YMEP.PhaseEvaluation.root_exists]], [[YMEP.PhaseEvaluation.root_unique]], [[YMEP.PhaseEvaluation.first_step_error]], [[YMEP.PhaseEvaluation.up_first_step]], [[YMEP.PhaseEvaluation.up_residual]], [[YMEP.PhaseEvaluation.up_root_exists_unique]], [[YMEP.PhaseEvaluation.up_first_step_error]], [[YMEP.PhaseEvaluation.up_mass_error]], [[YMEP.BackReaction.picardSeq_zero]], [[YMEP.BackReaction.picardSeq_succ]], [[YMEP.BackReaction.picardSeq_one]], [[YMEP.BackReaction.picardSeq_step_le]], [[YMEP.BackReaction.picardSeq_dist_fp]], [[YMEP.BackReaction.bare_dist_fp]], [[YMEP.BackReaction.picardSeq_error]], [[YMEP.BackReaction.picardSeq_one_error]], [[YMEP.BackReaction.picardSeq_mass_error]], [[YMEP.BackReaction.first_backreaction_shift]], [[YMEP.BackReaction.first_backreaction_le]], [[YMEP.BackReaction.step_sub_bare_le]], [[YMEP.BackReaction.frozen_asymptotic_bound]], [[YMEP.BackReaction.up_first_backreaction_bound]], [[YMEP.BackReaction.up_frozen_vs_root_mass]].

**Strength $N_c=10$.** The scattering at a four-valent crossing is described by a symmetric unitary $4\times4$ matrix, with $4\cdot5/2=10$ real parameters, which equals the conformal-group dimension $\dim\mathrm{SO}(4,1)$ of §3.1. Independently, the Breit–Wigner phase of $n$ unit-width channels (total width the sum of the partial widths; Mahaux–Weidenmüller 1969; ideal coupling, Brouwer 1995; Savin 2017) is $\arctan$ of the sum of the half-widths, with prefactor $m/\pi$ ($m=2$): widths add inside one $\arctan$, so the vertex strength of ten unit channels is $10$.

**Response derived from the nonlinear channel action.** For $n$ independent identical ideal channels with common trace $a$, §6.1 gives, after dividing by $\sqrt g$,
$$B_n(a)=4n(1-\cos(a/2)),\qquad J_n(a)=B_n'(a)=2n\sin(a/2),\qquad R_n(a)=J_n'(a)=n\cos(a/2).$$
At the vacuum $R_n(0)=n$. The induced connection is $U_n(a;k)=\exp[-2i\arctan(n\cos(a/2)/k)]$. Two crossings, vacuum evaluation and the prescribed bare wavenumber $k=N$ therefore give $-(2/\pi)\arctan(n/N)$. With $n=N_c$ and the radiative multiplier below, this equals $\delta_{PN}$. The unit-channel model thus has a derived response. Relating the ten crossing parameters to ten independent unit channels remains a microscopic matching requirement. The single-kink Darboux ratio of §6.1 depends on its inverse width $\kappa$; it does not turn a dimension count into a width or replace a sum of scattering phases with the phase of summed responses.

> **Formal verification:** [[YMEP.NonlinearConnection.normalized_channel]], [[YMEP.NonlinearConnection.channelAction_hasDeriv]], [[YMEP.NonlinearConnection.channelFlux_hasDeriv]], [[YMEP.NonlinearConnection.vacuum_linearResponse]], [[YMEP.NonlinearConnection.scattering_connection]], [[YMEP.NonlinearConnection.induced_frozen_slip]].

**Multiplier $1+\alpha(N_c+\pi)$.** Corrections from separate scales multiply (factorisation of QED corrections, Hill–Plestid 2023). The product $(1+\pi\alpha)(1+N_c\alpha)=1+\alpha(N_c+\pi)+\pi N_c\alpha^2$: the factor $1+\pi\alpha$ is the Sommerfeld–Gamow–Sakharov Coulomb factor (Arbuzov et al. 2011) $T(\eta)=\eta/(1-e^{-\eta})$, $\eta=2\pi\alpha/v$, at $v=1$, to first order; the factor $1+N_c\alpha$ is the first order of $N_c$ independent vertex factors $(1+\alpha)$. The omitted term satisfies $\pi N_c\alpha^2<1.7\times10^{-3}$, and the whole multiplier changes $\delta_{PN}(5)$ by less than the up-quark uncertainty $0.07\,\mathrm{MeV}/m_0$.

> **Formal verification:** [[YMEP.PNBridge.ring_delta_identity]], [[YMEP.PNBridge.ring_delta_solution]], [[YMEP.PNBridge.winding_slip]], [[YMEP.PNBridge.beta_ring]], [[YMEP.PNBridge.deltaPN_eq_ringSlip]], [[YMEP.PNBridge.ringSlip_pos_of_repulsive]] (repulsive $\beta>0$ gives a positive shift), [[YMEP.PNBridge.deltaPN_eq_attractive_ringSlip]] ($\delta_{PN}$ is the attractive branch $\beta=-N_c/N$), [[YMEP.PNBridge.crossings_per_unit_linking]], [[YMEP.PNBridge.unit_linking_two_vertices]], [[YMEP.PNBridge.symUnitaryDim_eq]], [[YMEP.PNBridge.crossing_vertex_params]], [[YMEP.PNBridge.sym4_entries]], [[YMEP.PNBridge.symUnitary_eq_conformal]], [[YMEP.PNBridge.Nc_from_crossing]], [[YMEP.PNBridge.sommerfeld_series_check]], [[YMEP.PNBridge.sommerfeld_first_order]], [[YMEP.PNBridge.mult_product_first_order]], [[YMEP.PNBridge.mult_product_gap_lt]], [[YMEP.PNBridge.bernoulli_vertices]], [[YMEP.PNBridge.multiplier_effect_lt_sigmaN_up]], [[YMEP.PNBridge.deltaPN_half_at_Nc]], [[YMEP.PNBridge.strong_pinning_iff]], [[YMEP.BW.bw_halfwidth_sum]], [[YMEP.BW.bw_phase]], [[YMEP.BW.deltaPN_eq_bw]], [[YMEP.BW.bw_additive_vs_single]], [[YMEP.BW.Nc_units]], [[YMEP.BW.vertexStrength_eq_Nc]], [[YMEP.AlphaParams.deltaPN_neg]], [[YMEP.AlphaParams.deltaPN_gt]], [[YMEP.SlipTerms.deltaPN_via_crossings]].

### 6.3 Crystal parameters

All three parameters of the extended phase-slip offset (FREE knots and wide LOCKED knots, §6.4) follow from $\alpha$, the Casimir weights of the Alexander operator and the integer $N_c$.

**Tension $\xi$.** The lattice tension is the coupling $\alpha$ reduced by the first-order Sommerfeld factor $S=1+\pi\alpha$ weighted by the two-strand weight $w=|{\rm amp}_1(\zeta)|^2$ of §4.5:
$$\xi_w=\alpha\bigl(1-w\,(S-1)\bigr)=\alpha(1-w\pi\alpha).$$
The weight is $w=1$ at $\zeta=1$, $w=0$ at $\zeta=-1$, and $w=\cos^2(\pi/10)$ at $\zeta=e^{2\pi i/10}$, which is the tension used here, $\xi=\alpha(1-\pi\alpha\cos^2(\pi/10))$; the order is $\xi(1)<\xi(\cos^2)<\xi(0)=\alpha$. Equivalently $\xi=\xi(c)=\alpha(1-c\alpha)$ with $c=\pi w$: $c=0$ is the sine-Gordon limit $\xi=\alpha$, and $c=\pi\cos^2(\pi/10)$ is the value used here.

**Geometric phase $\varphi_{\mathrm{geom}}$.** In the $SU(2)_k$ Wess–Zumino–Witten model the spin-$\tfrac12$ conformal weight is $h_{1/2}=\dfrac{3}{4(k+2)}$. The model's real geometric phase parameter is
$$\varphi_{\mathrm{geom}}=4h_{1/2}(k)-1=-\frac{k-1}{k+2}.$$
It is $0$ at $k=1$ (fermions) and $-\tfrac34$ at $k=N_c=10$ (bosons, $k+2=12$). This parameter is prescribed as an angle in radians; it is not the standard WZW twist angle $2\pi h$. The sector offset is $\delta_{\mathrm{sector}}=\bigl(\varphi_{\mathrm{geom}}(\mathrm{rep})-\varphi_{\mathrm{geom}}(\mathrm{fermion})\bigr)/2\pi$.

**Zak phase $\varphi_{\mathrm{Zak}}$.** The phase accumulated along the $N_c$ bonds of the cell is $N_c\,b$ with the per-bond phase $b$ the **finite-elongation measure** of the bond stretched by $\lambda=1+\varepsilon$:
$$b=\tfrac12(\lambda^2-1)=\varepsilon+\tfrac12\varepsilon^2 \quad(\text{Green–Lagrange measure}),\qquad \varepsilon=\sqrt\alpha,$$
because $\alpha$ is the ratio of the bond energy to its reference energy, quadratic in the elongation. This measure is the exact quadratic one (it vanishes for rigid rotations, whereas the linearised measure of a rotation is $\cos\theta-1\neq0$). With $b=\sqrt\alpha+\alpha/2=\bigl((1+\sqrt\alpha)^2-1\bigr)/2$:
$$\varphi_{\mathrm{Zak}}=N_c\Bigl(\sqrt\alpha+\frac\alpha2\Bigr)=\sqrt\alpha\,N_c\Bigl(1+\frac{\sqrt\alpha}{2}\Bigr)\in(0.89073219,\,0.89073220).$$
The identification of this finite-strain scalar with a boundary angle is a model prescription; the strain identity does not itself compute a Berry holonomy. This slip parameter $\varphi_{\mathrm{Zak}}\simeq0.89073219$ is distinct from the Alexander evaluation angle $\arg\zeta=2\pi/10\simeq0.62831853$ in §5.2. Since $\varphi_{\mathrm{Zak}}\notin\{0,\pi\}$ it is not quantised. For crystals without inversion symmetry the Zak phase need not be $0$ or $\pi$ (Martí-Sabaté–Torrent 2021, ref. 25), and the parity phase $P_{\pi/a}P_0=\pm1$ and the Zak phase are distinct. Since $\alpha$ is an input, $\varepsilon=\sqrt\alpha$ is the strain whose energy ratio is the input $\alpha$.

> **Formal verification:** [[YMEP.CrystalDer.weight_one]], [[YMEP.CrystalDer.weight_neg_one]], [[YMEP.CrystalDer.weight_zeta]], [[YMEP.CrystalDer.xiW_one]], [[YMEP.CrystalDer.xiW_zero]], [[YMEP.CrystalDer.xiW_zeta]], [[YMEP.CrystalDer.xiW_sommerfeld]], [[YMEP.CrystalDer.xiW_order]], [[YMEP.CrystalDer.phiBoson_wzw]], [[YMEP.CrystalDer.phiBoson_one]], [[YMEP.CrystalDer.phiBoson_eq_zero_iff]], [[YMEP.CrystalDer.phiBoson_ten_wzw]], [[YMEP.CrystalDer.phiZak_per_bond]], [[YMEP.CrystalDer.greenLagrange]], [[YMEP.CrystalDer.greenLagrange_one_add]], [[YMEP.CrystalDer.strain_of_energy_ratio]], [[YMEP.CrystalDer.phiZak_green]], [[YMEP.CrystalDer.phiZak_green_ten]], [[YMEP.CrystalDer.greenLagrange_rotation]], [[YMEP.CrystalDer.linear_strain_rotation]], [[YMEP.AlphaParams.xi_lt_alpha]], [[YMEP.AlphaParams.xi_alpha_bounds]], [[YMEP.AlphaParams.phiBoson_ten]], [[YMEP.Crystal.xi_val]], [[YMEP.ScanC.xi_sg_limit]], [[YMEP.ScanC.xi_berry_eq_mode0]], [[YMEP.Crystal.sqrtAlpha_bounds]], [[YMEP.Crystal.phiZak_val]], [[YMEP.Crystal.phiZak_not_quantized]], [[YMEP.Crystal.parity_phase_pm_one]].

### 6.4 Extended phase-slip branch (FREE knots and wide LOCKED knots $N>N_c$): vertex, Friedel and sector terms

$$\delta_{\mathrm{slip}}=\delta_{\mathrm{vertex}}+\delta_{\mathrm{Friedel}}+\delta_{\mathrm{sector}} .$$

**Vertex term.** With $C=\pi/(2N_c\xi)$ and $\nu=N_c\xi$ (so $\nu C=\pi/2$),
$$\delta_{\mathrm{vertex}}(N)=\frac\nu\pi\Bigl[N\arctan\frac CN-207\arctan\frac C{207}\Bigr],\qquad|\delta_{\mathrm{vertex}}|\le\tfrac12 ,$$
anchored to zero at the muon, $N=207$. It is the same $\arctan$ vertex phase as $\delta_{PN}$, at the weak coupling $\nu=N_c\xi$.

**Friedel term.** Hard-wall scattering supplies sinusoidal interference and an integrated-density correction proportional to $\sin\Theta/\Theta$ (Friedel). The following constant-amplitude winding offset is a separate phenomenological prescription, not that integrated-density profile. With wavenumber $K_F$, phase $\varphi_{\mathrm{Zak}}$ and amplitude $A_F$,
$$\delta_{\mathrm{Friedel}}(N)=A_F\bigl[\sin(K_FN+\varphi_{\mathrm{Zak}})-\sin(207K_F+\varphi_{\mathrm{Zak}})\bigr],\qquad |\delta_{\mathrm{Friedel}}|\le2A_F,$$
anchored to zero at $N=207$. The wavenumber is the zero-point strain of $d=3$ spatial modes, each of zero-point amplitude $\xi/2$ (as in the harmonic oscillator zero-point energy $\tfrac d2\hbar\omega$; zero-point mode locking in the Frenkel–Kontorova chain: Hu–Li–Zhao 2001, ref. 17):
$$K_F=\sum_{i<d}\frac\xi2=\frac d2\,\xi=\frac32\,\xi ,$$
and the coefficient $\tfrac32$ holds for $d=3$ only. The three readings of $\tfrac32$ (as $s+1$ for spin $s=\tfrac12$, as $2j(j+1)$ for $j=\tfrac12$, and as $d/2$) agree at $s=\tfrac12$; $s+1=2j(j+1)$ holds only at $j=\tfrac12$ (or $-1$). The amplitude is the spin magnitude over the closure ratio,
$$A_F=\frac{\sqrt{3/4}}{\xi\,R^*},\qquad A_F K_F=\frac{3\sqrt3}{4R^*},$$
where $\sqrt{3/4}=\sqrt{s(s+1)}$ is the spin magnitude and $R^*$ the lepton closure of §6.5; $\xi$ cancels in the product, whose content is the single constant $\tfrac{3\sqrt3}4=\tfrac32|S|$. Numerically $0.58<A_F<0.6$ at $\xi=0.0071$, and $1/R^*$ differs from $m_e/m_\mu$ by less than $3\times10^{-9}$. The closure value $A_F^{\mathrm{closure}}$ differs from the value computed from the measured mass ratio by $10^{-7}$ to $6\times10^{-7}$.

**Sector term.** $\delta_{\mathrm{sector}}=\varphi_{\mathrm{geom}}/2\pi$-shift of §6.3: $0$ for fermions, $-\tfrac3{8\pi}$ for bosons.

**Coefficient comparisons.** The current baseline is Table 3 with its stated common tension and assignments. Earlier coefficient scans used different conventions; their aggregate discrepancies are not substituted for the present statistic, and no exclusion level is inferred from them here.

**Scattering identities and extended-slip identifications.**
In the discrete 1D chain of the knot, a localized crossing barrier of strength $\nu$ has transmission amplitude $t(\nu, k) = \frac{2k}{2k + i\nu}$ and reflection amplitude $r(\nu, k) = \frac{-i\nu}{2k + i\nu}$ (Langreth 1966; Calogero 1967). Unitarity is exact: $|t|^2 + |r|^2 = 1$. For $k>0$, the phase delay is $\theta_t=\arg(t)=-\arctan(\nu/(2k))$. To obtain the prescribed positive cumulative magnitude $f(N)=N\arctan(C/N)\le C$, the model identifies $k_N=\nu N/(2C)$, uses $N$ equal phase contributions, and changes from delay to its magnitude. These identifications are additional to scattering unitarity. Subtracting the muon reference anchor $N_{\rm ref} = 207$ isolates $\delta_{\mathrm{vertex}}(N) = \frac{\nu}{\pi}[N\arctan(C/N) - 207\arctan(C/207)]$, with $|\delta_{\mathrm{vertex}}| \le 1/2$. The backscattering of counter-propagating waves produces the standing-wave density modulation $|\psi|^2 - (1+|r|^2) = 2\mathrm{Re}(r e^{-2i K_F x})$, providing a sinusoidal building block. Choosing its coordinate/phase, amplitude, and conversion to a winding correction gives the prescribed $\delta_{\mathrm{Friedel}}(N) = A_F[\sin(K_FN + \varphi_{\mathrm{Zak}}) - \sin(207K_F + \varphi_{\mathrm{Zak}})]$. The invariant product $A_F K_F = \frac{3\sqrt{3}}{4 R^*}$ cancels the lattice tension $\xi$. The total extended slip satisfies $|\delta_{\mathrm{extended}}| \le 2$, and under the framing extension boundary response gives $m(N) = m_0 |N + \delta_{\mathrm{extended}}(N)|$.

> **Formal verification:** [[YMEP.PhaseSlip.deltaVertex_anchor]], [[YMEP.PhaseSlip.deltaFriedel_anchor]], [[YMEP.PhaseSlip.nuC_eq]], [[YMEP.PhaseSlip.abs_deltaVertex_le]], [[YMEP.PhaseSlip.abs_deltaFriedel_le]], [[YMEP.PhaseSlip.A_friedel_bounds]], [[YMEP.PhaseSlip.delta_sector_boson_bounds]], [[YMEP.SlipTerms.friedel_slope]], [[YMEP.SlipTerms.K_F_readings]], [[YMEP.SlipTerms.zeroPoint_eq]], [[YMEP.SlipTerms.K_F_zero_point]], [[YMEP.SlipTerms.zeroPoint_coeff_unique]], [[YMEP.SlipTerms.friedelRel_abs_le]], [[YMEP.SlipTerms.AF_envelope]], [[YMEP.SlipTerms.AF_closure_envelope]], [[YMEP.SlipTerms.closure_vs_measured]], [[YMEP.Crystal.Cv_val]], [[YMEP.Crystal.nu_val]], [[YMEP.Crystal.KF_val]], [[YMEP.Crystal.AF_val]], [[YMEP.Crystal.AF_eq_PhaseSlip]], [[YMEP.Inputs.AF_val_tight]], [[YMEP.Inputs.AF_measured_val]], [[YMEP.Inputs.AF_closure_vs_measured]], [[YMEP.ExtendedPhaseSlip.scattering_unitarity]], [[YMEP.ExtendedPhaseSlip.transAmp_re]], [[YMEP.ExtendedPhaseSlip.transAmp_im]], [[YMEP.ExtendedPhaseSlip.transAmp_phase_ratio]], [[YMEP.ExtendedPhaseSlip.wave_interference_density]], [[YMEP.ExtendedPhaseSlip.cumulative_phase_le]], [[YMEP.ExtendedPhaseSlip.deltaVertex_anchor_207]], [[YMEP.ExtendedPhaseSlip.deltaFriedel_anchor_207]], [[YMEP.ExtendedPhaseSlip.friedel_slope_invariant]], [[YMEP.ExtendedPhaseSlip.extended_slip_bounded]], [[YMEP.ExtendedPhaseSlip.extended_mass_eq_model]], [[YMEP.ExtendedPhaseSlip.extended_subdivision_attained]].

### 6.5 The lepton closure $R^*$ and the electron

The electron ($N=1$) is the reference of the lepton sector. Its offset $\delta_e(R)=A-B\ln R$ with $R=N_\mu/(1+\delta_e(R))$ closes on itself: the ratio $R=m_\mu/m_e$ enters $\delta_e$ through $\ln R$ and $R$ is itself determined by $\delta_e$. The map $F(R)=N_\mu/(1+\delta_e(R))$ sends $[200,210]$ into itself with Lipschitz constant $1/50000$, hence is a contraction: the fixed point $R^*$ exists and is unique (Banach), and three iterations from any start in the interval are within $10^{-13}$ of it:
$$206.76838<R^*<206.76839 .$$
The electron offset has a QED term $\delta_{\mathrm{QED}}=\frac\alpha{2\pi}(1-\xi L)$, $L=\ln(m_\mu/m_e)$, and an anchored boundary term $\delta_{BE}=\frac\alpha{2\pi}\,\xi\,\frac{\ln N_c}{2\pi}\Bigl(\frac1N-\frac1{N_{\rm ref}}\Bigr)$, which vanishes at $N=N_{\rm ref}$ and equals $\frac\alpha{2\pi}\xi\frac{\ln N_c}{2\pi}\frac{206}{207}$ at $N=1$, $N_{\mathrm{ref}}=207$ (positive for $N<N_{\mathrm{ref}}$). The residual theory error of the electron row is $\sigma_{\mathrm{th}}=(\alpha/2\pi)^2m_0$.

**Dirichlet-to-Neumann operator reduction and mass identity.**
Under the framing-phase extension of Postulate 3 (Symanzik 1981; Bordag, Hennig & Robaschik 1992; Behrndt, Malamud & Neidhardt 2017), the boundary Dirichlet-to-Neumann response of the unit-winding $N=1$ knot ribbon is $\Lambda(R) = 1 + \delta_e(R)$. At the contraction fixed point $R^*$, the boundary response satisfies the exact scalar eigenvalue identity $\Lambda(R^*) = 1 + \delta_e(R^*) = N_\mu / R^*$. Under the framing subdivision boundary action, this fixes the model electron mass to $m_e^{\rm model} = m_0 |1 + \delta_e(R^*)| = m_0 (N_\mu / R^*) = m_\mu^{\rm model} / R^*$, or equivalently $m_e^{\rm model} \cdot R^* = m_\mu^{\rm model} = 207 m_0$. The measured ratio $m_\mu/m_e=206.76828$ differs from $R^*=206.76838$ in the seventh significant digit; the rows of Table 3 compare these model masses with the data. Thus the prescribed correction closes self-consistently on the unit-mode boundary eigenvalue $1+\delta_e(R^*)$; no field-theoretic vacuum-polarization calculation is supplied by that scalar identity.

> **Formal verification:** [[YMEP.Lepton.log_enclosure]], [[YMEP.Lepton.F_eq_lepStep]], [[YMEP.Lepton.F_maps]], [[YMEP.Lepton.F_lipschitz]], [[YMEP.Lepton.g_contracting]], [[YMEP.Lepton.Rstar_fixed]], [[YMEP.Lepton.Rstar_unique]], [[YMEP.Lepton.Rstar_apriori]], [[YMEP.Lepton.three_iterations_close]], [[YMEP.Lepton.Rstar_bounds]], [[YMEP.Lepton.Ac_bounds]], [[YMEP.Lepton.Bc_bounds]], [[YMEP.AlphaParams.deltaBE_anchor]], [[YMEP.AlphaParams.deltaBE_pos_of_lt]], [[YMEP.AlphaParams.deltaBE_electron]], [[YMEP.AlphaParams.sigmaTh_alpha_bounds]], [[YMEP.ScanC.lepton_fixed_iff]], [[YMEP.ScanC.deltaQEDElectron_eq]], [[YMEP.ScanC.afried_eq]], [[YMEP.LeptonBoundary.boundaryResponse_pos]], [[YMEP.LeptonBoundary.boundaryResponse_fixed]], [[YMEP.LeptonBoundary.electron_mass_eq_fixed]], [[YMEP.LeptonBoundary.electron_muon_mass_ratio]], [[YMEP.LeptonBoundary.electron_subdivision_attained]], [[YMEP.LeptonBoundary.electron_mass_eq_model]].

### 6.6 Endpoint tension checks

The common tension used for every non-breather row in Table 3 is $\xi=\alpha[1-\pi\alpha\cos^2(\pi/10)]$. The endpoint weights $w=1$ and $w=0$ give the alternative values $\xi=\alpha(1-\pi\alpha)$ and $\xi=\alpha$, respectively. Recomputing the closure at these endpoints reproduces the alternative offsets $0.147799$ (strange, at $w=1$), $0.291949$ (bottom, at $w=0$) and $0.080615$ ($W$, at $w=0$). The opposite endpoints give $0.148835$ (strange, $w=0$), $0.298329$ (bottom, $w=1$) and $0.352576$ ($W$, $w=1$) ([[YMEP.Audit4.strange_c_zero]], [[YMEP.Audit4.bottom_c_pi]], [[YMEP.Audit4.W_c_pi]]). These are checks of different tension conventions, not the offsets used in Table 3. The table consistently uses the common tension and the certified values $0.147913$, $0.390594$ and $-0.721559$.
> **Formal verification:** [[YMEP.HandTyped.strange_c_pi]], [[YMEP.HandTyped.bottom_c_zero]], [[YMEP.HandTyped.W_c_zero]], [[YMEP.AlphaParams.xi_alpha_bounds]].

---

## 7. Assigning integers to particles

The spectrum $m(N)$ of §6 is defined for every stable $N$ without reference to a measured mass. This section states how each of the 12 particles (electron, muon, tau, up, down, strange, charm, bottom, top, $W$, $Z$, Higgs) is assigned its integer. The assignment has two parts: four integers are **fixed** by the derivation (electron, muon, tau, up) and eight are **selected** by maximum likelihood from the measured mass (down, strange, charm, bottom, top, $W$, $Z$, Higgs).

### 7.1 Fixed integers

**Electron and up quark.** The electron is the unit knot, $N_e=1$ (§6.5). The up quark is the lightest LOCKED knot, $N_u=N_c/2=5$ (§5.3): $m_u=2.1579$ MeV.

**The lepton triple from a $\mathbb{Z}_3$-symmetric mass matrix.** Consider a Hermitian $3\times3$ matrix $M=a\,\mathbb 1+b\,e^{i\varphi}P+b\,e^{-i\varphi}P^{2}$ on the three lepton generations, invariant under the cyclic permutation $P$ of the generations. The shift operator $P$ has eigenvalues $e^{i 2\pi k/3}$, and in standard Lie-algebraic and operator representations the unitary phase twist $e^{i\varphi}$ is parametrized by a dimensionless real scalar $\varphi \in \mathbb{R}$. In mathematical analysis, transcendental arguments of trigonometric functions are evaluated in radians (the coherent dimensionless SI unit for plane angle). The eigenvalues of $M$ are
$$\lambda_k=a+2b\cos\!\Bigl(\varphi+\frac{2\pi k}{3}\Bigr),\quad k=0,1,2,\qquad \sum_k\lambda_k=3a,\qquad \sum_k\lambda_k^2=3a^2+6b^2 .$$
On a positive-eigenvalue branch (as for the specified phase below), write $\sqrt{m_k}\propto\lambda_k$ and $Q=\sum m_k/(\sum\sqrt{m_k})^2=\sum\lambda_k^2/(\sum\lambda_k)^2$,
$$Q=\frac13+\frac{2b^2}{3a^2},\qquad Q=\frac23\iff b^2=\frac{a^2}2 .$$
The quantity $\sum\lambda^2$ splits into the symmetric (singlet) part $3a^2$ and the doublet part $6b^2$, with singlet weight $p_s=3a^2/(3a^2+6b^2)$ and $Q=1/(3p_s)$. By the maximum-entropy principle (Jaynes) the unbiased split between the two sectors is $p_s=\tfrac12$, the maximum of the binary entropy $H(p)=-p\ln p-(1-p)\ln(1-p)=\ln 2$, attained only at $p=\tfrac12$. Hence $Q=\tfrac23$: this is Koide's relation (Koide 1982; Rivero–Gsponer 2005, ref. 30; Sumino 2009; Shulga 2026; for entropy and flavor-interaction readings see ref. 81), the statement that the vector $(\lambda_k)$ makes the angle $45^\circ$ with $(1,1,1)$. The phase enters the characteristic polynomial only through $3\varphi$: the elementary symmetric functions of the $\lambda_k$ are $e_1=3a$, $e_2=3a^2-3b^2$, $e_3=a^3-3ab^2+2b^3\cos3\varphi$.

**Normalized cyclic Green-function prescription for $\varphi=2/9$ rad.** On the specified unit-radius circle, the mean-zero Green function of $-d^2/d\theta^2$ is
$$G(\theta)=\frac1\pi\sum_{n=1}^{\infty}\frac{\cos(n\theta)}{n^2}=\pi B_2\!\left(\frac{\theta}{2\pi}\right),\qquad B_2(x)=x^2-x+\frac16.$$
The Fourier identity is NIST DLMF 24.8.1 (ref. 82). Define the normalized adjacent-node drop by dividing the Green-function difference by $\pi$:
$$\gamma(\mathbb Z_k)=\frac{G(0)-G(2\pi/k)}\pi=B_2(0)-B_2(1/k)=\frac{k-1}{k^2}=\frac1{\pi^2}\sum_{n=1}^{\infty}\frac{1-\cos(2\pi n/k)}{n^2}.$$
For $k=3$ this is $2/9$. Equivalently, the nonzero coset weight is $3/2$, so the normalized sum is $(3/2)(1-1/9)(\zeta(2)/\pi^2)=2/9$.

The same scalar has a finite variational derivation. A unit current splits between the two paths of a cycle, of weights $r,s>0$, with energy
$$rI^2+s(1-I)^2=\frac{rs}{r+s}+(r+s)\left(I-\frac{s}{r+s}\right)^2.$$
For adjacent nodes of a unit-weight $k$-cycle, the paths have weights $1$ and $k-1$; the attained minimum is $(k-1)/k$, the effective resistance (Kook, ref. 87). Dividing by the cycle length $k$ gives $\gamma(\mathbb Z_k)=(k-1)/k^2$, hence $2/9$ for three sites. This derives the normalized scalar by minimizing a positive quadratic action. With an explicit scalar-to-angle coupling $c$, the induced angle is $\varphi(c)=2c/9$; the manuscript's radian prescription is $c=1$.

> **Formal verification:** [[YMEP.CyclicPhaseReduction.current_completion]], [[YMEP.CyclicPhaseReduction.current_minimum]], [[YMEP.CyclicPhaseReduction.current_attained]], [[YMEP.CyclicPhaseReduction.adjacent_cycle_resistance]], [[YMEP.CyclicPhaseReduction.normalized_cycle_cost]], [[YMEP.CyclicPhaseReduction.z3_normalized_cost]], [[YMEP.CyclicPhaseReduction.normalized_cost_eq_lepton_prescription]], [[YMEP.CyclicPhaseReduction.inducedAngle_formula]], [[YMEP.CyclicPhaseReduction.unit_coupling_recovers_phase]].

The model **identifies** the twist angle, expressed in radians, with this normalized drop: $\varphi:=\gamma(\mathbb Z_3)=2/9$. The value $2/9$ for this phase is Brannen's parametrization of the charged-lepton masses (Brannen 2006, ref. 5). What the present construction adds is the normalized Green-function reading of that value, not the value itself. This is a phase prescription, in addition to the circle metric and Green-function normalization; the Green identity does not derive vacuum alignment or force a physical holonomy. It is also not conversion of $2/9$ turns to radians. The Lean theorem `phi_Z3_unique` evaluates the phase conditional on that identification; the Green-operator/Fourier correspondence is cited analysis rather than a theorem formalized in that module.

With the separate binary-sector entropy prescription, $Q=2/3$ and $3\varphi=2/3$ rad share a numerical rational value. This equality supplies no additional dynamical relation between the mass ratio and the holonomy. Equal weighting of these two sectors is a specified reference measure; uniform weighting of three individual states would be a different entropy problem.

**Dependency order of the lepton integers.** With $a=1$, $2b=\sqrt2$ and the prescribed phase, the positive eigenvalues obey $\lambda_e<\lambda_\mu<\lambda_\tau$. First, before introducing the electron closure or any anchor containing $207$, the raw ratio satisfies
$$206.77<\left(\frac{\lambda_\mu}{\lambda_e}\right)^2<206.771,\qquad \operatorname{round}\!\left[\left(\frac{\lambda_\mu}{\lambda_e}\right)^2\right]=207.$$
This fixes the odd anchor $N_\mu=207$ from the prescribed circulant alone. Next use that integer in the anchored offsets and electron fixed point of §6.5. The corrected ratios, now well-defined without a circular determination of the anchor, satisfy
$$\left(\frac{\lambda_\mu}{\lambda_e}\right)^2(1+\delta_e)\in(206.99,207.02),\qquad \left(\frac{\lambda_\tau}{\lambda_e}\right)^2(1+\delta_e)\in(3481.2,3481.7).$$
The first is a consistency check of the already fixed muon integer; the second has the unique nearest odd integer $3481$. These intervals hold for every $R\in[200,210]$. Evaluating the prescribed tau slip at that label and subtracting it gives $(3481.0,3481.4)$, an additional check rather than a premise for determining the label. No measured lepton mass enters this ordered calculation. Integer rounding is a model identification; it does not make the final corrected masses exact eigenvalues of the original circulant.

**The tau from the electron and muon alone.** Here $u,v,x$ denote square roots of masses, not the circulant coefficients $a,b$ above. For given $u,v\ge0$ the value $x=2(u+v)+\sqrt{3(u^2+v^2)+12uv}$ solves $Q(u,v,x)=(u^2+v^2+x^2)/(u+v+x)^2=\tfrac23$. For the electron and muon knots ($m\propto N$, $\sqrt m\propto\sqrt N$), $(u,v)=(1,\sqrt{207})$, and
$$x^2\in(3480.995,\,3480.998),\qquad 3481=59^2,\qquad |Q(1,\sqrt{207},59)-\tfrac23|<2\times10^{-7}.$$
The model's three lepton masses satisfy $|Q-\tfrac23|\le4\times10^{-6}$, with the prescribed $\mathbb{Z}_3$ boundary phase satisfying $3\varphi=2/3$ rad and the resulting mass triple satisfying the stated approximate Koide relation.

**The muon from the mass quantum.** From §4.6, $m_\mu/m_0\in(206.9999,\,207.0002)$. Under a uniform fractional-part diagnostic, the event of lying in an integer-translated interval of width $0.0003$ has probability $3\times10^{-4}$; this is not a model evidence. Moreover, $207$ is the only integer within $0.99$ of it. This ratio is a consistency check using the measured muon mass. The mass-independent route to its integer is the $\mathbb{Z}_3$-symmetric lepton matrix above, conditional on its equal singlet/doublet sector-weight prescription and the prescribed cyclic boundary phase $\varphi=2/9$. With $\delta_\mu=0$ (the anchor of the offsets, §6) the muon mass is $m_0\cdot207=105.6583$ MeV.

> **Formal verification:** [[YMEP.Circ.sum_lam]], [[YMEP.Circ.sum_sq_lam]], [[YMEP.Circ.Q_circulant]], [[YMEP.Circ.Q_two_thirds_iff]], [[YMEP.Circ.lamE_b]], [[YMEP.Circ.lamM_b]], [[YMEP.Circ.lamT_b]], [[YMEP.Circ.circ_mu]], [[YMEP.Circ.circ_tau]], [[YMEP.LeptonPhase.B2_diff]], [[YMEP.LeptonPhase.B2_diff_three]], [[YMEP.LeptonPhase.cyclicGreenCost_three]], [[YMEP.LeptonPhase.z3_harmonic_sum_identity]], [[YMEP.LeptonPhase.phi_Z3_eq]], [[YMEP.LeptonPhase.three_phi_Z3]], [[YMEP.LeptonPhase.three_phi_eq_maxent_Q]], [[YMEP.LeptonPhase.phi_Z3_unique]], [[YMEP.LeptonPhase.raw_mu_round]], [[YMEP.LeptonPhase.lamE_eq_circ]], [[YMEP.LeptonPhase.lamM_eq_circ]], [[YMEP.LeptonPhase.lamT_eq_circ]], [[YMEP.LeptonPhase.derived_circ_mu]], [[YMEP.LeptonPhase.derived_circ_tau]], [[YMEP.KoideQ.ent_le]], [[YMEP.KoideQ.ent_eq_iff]], [[YMEP.KoideQ.Q_eq_inv]], [[YMEP.KoideQ.maxent_iff_Q]], [[YMEP.KoideQ.e2_circ]], [[YMEP.KoideQ.e3_circ]], [[YMEP.KoideQ.model_Q]], [[YMEP.KoideQ.model_cos3phi]], [[YMEP.KoideQ.ent_le_all]], [[YMEP.KoideQ.uE_bounds]], [[YMEP.KoideQ.uM_bounds]], [[YMEP.KoideQ.uT_bounds]], [[YMEP.ParticleN.muon_integral]], [[YMEP.ParticleN.koide_solution]], [[YMEP.ParticleN.koide_tau]], [[YMEP.ParticleN.koide_integers]], [[YMEP.ParticleN.sqrt207_bounds]], [[YMEP.MLine.muon_ml]].

### 7.2 Selected integers: the nearest line is the maximum-likelihood line

The mass of each knot class is a sequence of lines $\ell_N=m_0|N+\delta(N)|$. For a measurement $x\pm\sigma$ the Gaussian likelihood of a line is $L(\ell)\propto\exp[-(x-\ell)^2/2\sigma^2]$, so for $\sigma>0$
$$L(\ell_a)\le L(\ell_b)\iff|x-\ell_b|\le|x-\ell_a| .$$
The line nearest to the datum is the maximum-likelihood line: the assignment rule of the paper (nearest line to the measured mass) is maximum-likelihood decoding. The eight data-selected rows use this rule with fixed measurement variance. The four fixed rows are predictions; their nearest-line certificates are additional checks rather than new selection rules. The formal certificates establish optimality in the stated family, with window and exterior bounds described in §7.4. A candidate-dependent marginalized variance would define a different likelihood and require its normalization term.

**Charm.** The charm row is assigned the separate two-constituent branch, called “breather” in the programs (§6.1), with prescribed mass $m=2Nm_0$. Among odd $N$, $2Nm_0$ is nearest to $1273.0$ MeV at $N=1247$ ($|\Delta|<0.01$ MeV); every other odd $N$ is more than $2$ MeV away. The odd $N$ with $|2Nm_0-1273.0|\le4.6$ MeV are exactly $1243,1245,1247,1249,1251$. The likelihood of $1247$ is the unique maximum among odd $N$; with a uniform prior over any finite set of odd $N$ that contains these five, the posterior probability of $1247$ is at most $\tfrac14$. The data fix the maximum-likelihood integer; they do not fix it with certainty.

**Heavy particles.** For $N\ge11$ (excluding the pair branch) the offset is the extended phase-slip offset of §6.4, for FREE and for wide LOCKED labels alike, $|\delta|\le2$, and the mass differences between candidates follow from $m=m_0|N+\delta|$. The measured uncertainty $\sigma$ admits the following numbers of odd candidates $N$ (windows of half-width $K$ around the selected integer):

| particle | $\sigma$ (MeV) | $K$ | odd candidates |
|---|---|---|---|
| top | 290 | 562 | 563 |
| Higgs | 110 | 210 | 211 |
| $W$ | 13.3 | 20 | 21 |
| bottom | 7 | 8 | 9 |

The selected integers are the nearest lines of these windows ($N_t=338091$, $N_H=245109$, $N_W=157455$, $N_b=8195$). Their identification margins (distance of the second-nearest line, in units of $\sigma_{\rm eff}$) are certified in §7.4.

> **Formal verification:** [[YMEP.MLine.gaussLik_le_iff]], [[YMEP.MLine.gaussLik_le_one]], [[YMEP.MLine.gaussLik_pos]], [[YMEP.MLine.charm_ml]], [[YMEP.MLine.neighbours_ge]], [[YMEP.MLine.charm_posterior_le]], [[YMEP.ParticleN.charm_nearest]], [[YMEP.Heavy.m0S_range]], [[YMEP.Heavy.window]], [[YMEP.Heavy.top_candidates]], [[YMEP.Heavy.top_candidates_card]], [[YMEP.Heavy.higgs_candidates]], [[YMEP.Heavy.higgs_candidates_card]], [[YMEP.Heavy.W_candidates]], [[YMEP.Heavy.W_candidates_card]], [[YMEP.Heavy.bottom_candidates]], [[YMEP.Heavy.bottom_candidates_card]], [[YMEP.Heavy.charm_candidates]], [[YMEP.Ident.charm_round]], [[YMEP.Ident.charm_best]].

### 7.3 Table 3: the 12 certified rows

$m_{\rm pred}=m_0|N+\delta_{\rm slip}|$ with $m_0=0.5104266$ MeV, $\delta_{\rm slip}$ to six decimals, $m_{\rm pred}$ to four decimals, $z=(m_{\rm pred}-m_{\rm meas})/\sigma_{\rm eff}$ to three decimals, where $\sigma_{\rm eff}$ uses the leading-integer scale response $v_i=\sigma_{m_0}N_i$ (total count $2N$ for the pair) and combines it with measurement uncertainty and, for the electron, the theory error $\sigma_{\rm th}$. The measured inputs and their sources are listed in Appendix A. A knot is LOCKED when $|N|\bmod10=5$.

| particle | rep. | $N$ | class | $\delta_{\rm slip}$ | $m_{\rm pred}$ (MeV) | $m_{\rm meas}\pm\sigma$ (MeV) | $z$ |
|---|---|---|---|---|---|---|---|
| electron | f | 1 | FREE ($\delta_e$) | $0.001120$ | $0.5110$ | $0.51099895\pm1.5\times10^{-10}$ | $-0.098$ |
| muon | f | 207 | FREE (anchor) | $0$ | $105.6583$ | $105.6583745\pm2.4\times10^{-6}$ | $-0.056$ |
| tau | f | 3481 | FREE | $0.266476$ | $1776.9310$ | $1776.93\pm0.09$ | $+0.011$ |
| up | f | 5 | LOCKED | $-0.772425$ | $2.1579$ | $2.16\pm0.07$ | $-0.030$ |
| down | f | 9 | FREE | $0.214224$ | $4.7032$ | $4.70\pm0.07$ | $+0.045$ |
| strange | f | 183 | FREE | $0.147913$ | $93.4836$ | $93.5\pm0.8$ | $-0.021$ |
| charm | f | $2\times1247$ (breather) | — | $0$ | $1273.0040$ | $1273\pm4.6$ | $+0.001$ |
| bottom | f | 8195 | LOCKED | $0.390594$ | $4183.1454$ | $4183\pm7$ | $+0.021$ |
| top | f | 338091 | FREE | $-0.294124$ | $172570.4925$ | $172570\pm290$ | $+0.002$ |
| $W$ | b | 157455 | LOCKED | $-0.721559$ | $80368.8534$ | $80369.2\pm13.3$ | $-0.026$ |
| $Z$ | b | 178651 | FREE | $-0.423256$ | $91188.0081$ | $91188\pm2$ | $+0.004$ |
| Higgs | b | 245109 | FREE | $0.426336$ | $125110.3733$ | $125110\pm110$ | $+0.003$ |

The displayed entries have certified ball enclosures around their printed centers (not, in every case, a unique nearest-rounding certificate): the offsets (`k_delta`), masses (`k_mass`) and pulls (`k_z`) of the rows are enclosures obtained from the exact constants $\pi$, $\cos^2(\pi/10)=(5+\sqrt5)/8$ and the certified enclosures of $\sin$ and $\arctan$ (Appendix A); the unrounded diagonal sum is approximately $0.01747412$ for the script conversion and leading-integer response. The sum of the three-decimal pulls printed in the table is $0.017374$; rounded pulls must not be used to reproduce the unrounded statistic.

> **Formal verification:** the rows are [[file:YMEP/BallRows.lean]] (`BR.<particle>_delta`, `_mass`, `_z`); the ball arithmetic is [[file:YMEP/BallArith.lean]] and its transcendental enclosures [[YMEP.Trig.sin_taylor]], [[YMEP.Trig.cos_taylor]], [[YMEP.Trig.abs_sin_sub_sin_le]], [[YMEP.Trig.abs_cos_sub_cos_le]], [[YMEP.Trig.arctan_enc]]; the same values by an independent route are [[file:YMEP/SlipNumerics.lean]]; the measured inputs are [[file:YMEP/PDGInputs.lean]]; the pulls enter the strand mass through [[YMEP.Strand.sigmaEff_ge_unc]], [[YMEP.Strand.sigmaEff_ge_sigmaM0]], [[YMEP.Strand.sigmaEff_pos]], [[YMEP.Strand.inside_iff_abs_z_le_one]], [[YMEP.Strand.charm_mass]]; the certified entries of Table 3 are checked against the printed values: [[YMEP.PreDraft.table3_stability]], [[YMEP.PreDraft.table3_z_chi2]], [[YMEP.PreDraft.table3_z_small]], [[YMEP.V2Checks.t3_electron_delta]], [[YMEP.V2Checks.t3_electron_mass]], [[YMEP.V2Checks.t3_muon_mass]], [[YMEP.V2Checks.t3_tau_delta]], [[YMEP.V2Checks.t3_tau_mass]], [[YMEP.V2Checks.t3_up_delta]], [[YMEP.V2Checks.t3_up_mass]], [[YMEP.V2Checks.t3_down_delta]], [[YMEP.V2Checks.t3_down_mass]], [[YMEP.V2Checks.t3_strange_mass]], [[YMEP.V2Checks.t3_charm_mass]], [[YMEP.V2Checks.t3_bottom_mass]], [[YMEP.V2Checks.t3_top_delta]], [[YMEP.V2Checks.t3_top_mass]], [[YMEP.V2Checks.t3_W_mass]], [[YMEP.V2Checks.t3_Z_delta]], [[YMEP.V2Checks.t3_Z_mass]], [[YMEP.V2Checks.t3_Higgs_delta]], [[YMEP.V2Checks.t3_Higgs_mass]], [[YMEP.V2Checks.m0S_tight]].

### 7.4 Identification margins

For each particle the assignment is checked against all rival lines: the integer $N^*$ is the best line ([[YMEP.Ident.id_electron]], and likewise for the other eleven rows), and the second-nearest line (the nearest rival) lies at a certified distance $d_2$, with $d_2/\sigma_{\rm eff}$ in an explicit interval ([[YMEP.Margin.margin_electron]] and the corresponding `margin_<particle>` and `margin_<particle>_ratio` theorems for the other rows). The margins are proved by interval arithmetic on a finite window around $N^*$ (radius $16$ for fermions, $12$ for breathers); for the infinite remainder of the family a bound separates the lines from the datum.

> **Formal verification:** [[YMEP.Ident.abs_delta_le_two]], [[YMEP.Ident.mPred_env]], [[YMEP.Ident.isBest_of_window]], [[YMEP.Ident.id_muon]], [[YMEP.Ident.id_tau]], [[YMEP.Ident.id_up]], [[YMEP.Ident.id_down]], [[YMEP.Ident.id_strange]], [[YMEP.Ident.id_bottom]], [[YMEP.Ident.id_W]], [[YMEP.Ident.id_Z]], [[YMEP.Ident.id_Higgs]], [[YMEP.Ident.id_top]], [[YMEP.Margin.ok_sound]], [[YMEP.Margin.margin_muon]], [[YMEP.Margin.margin_tau]], [[YMEP.Margin.margin_up]], [[YMEP.Margin.margin_down]], [[YMEP.Margin.margin_strange]], [[YMEP.Margin.margin_charm]], [[YMEP.Margin.margin_bottom]], [[YMEP.Margin.margin_top]], [[YMEP.Margin.margin_W]], [[YMEP.Margin.margin_Z]], [[YMEP.Margin.margin_Higgs]]; file: [[file:YMEP/MarginRows.lean]]. The program that lists the rivals reports the second-nearest rival $d_2$; the margin theorems prove this reading.

### 7.5 Neutrinos

**The neutral state.** The neutrino is the neutral twist triple $(0,0,0)$ with charge $\sum t/3=0$. It has no charge coupling to the mesh, so the vertex and Friedel terms of §6.4, which are pinning terms of a charged knot, do not apply; the strand equation $m=m_0|N+\delta|$ gives it no mass. The measured scale is $m_\nu/m_0\approx10^{-7}$, seven orders below the spectrum of §6.

> **Formal verification:** [[YMEP.Helon.twists_nu]], [[YMEP.Helon.charge_eq_q]].

**Elimination of a heavy block.** For a symmetric block matrix $\begin{psmallmatrix}a&c\\c&M\end{psmallmatrix}$ with $a<M$, the lowest eigenvalue $\lambda$ satisfies $(\lambda-a)(\lambda-M)=c^2$ and the Feshbach–Schur equation $\lambda=a-c^2/(M-\lambda)$, with
$$a-\frac{c^2}{M-a}\le\lambda\le a-\frac{c^2}{M-a+c^2/(M-a)},$$
so for $a=0$ the light mass lies in $[c^2/(M+c^2/M),\,c^2/M]$: quadratic in the coupling and inverse in the gap. This is the effective Hamiltonian of the light space, $H_1+C(E-H_2)^{-1}C^\dagger$ (Löwdin partitioning, Feshbach projection; Jin–Song, arXiv:1105.6168; Dvorak–Rinke 2018), and the dispersive shift $-g^2/\Delta$ of a far-detuned level (Sanz–Solano–Egusquiza, arXiv:1503.01369; Brion et al. 2006).

> **Formal verification:** [[YMEP.Nu.lightEig_char]], [[YMEP.Nu.gap_pos]], [[YMEP.Nu.lightEig_schur]], [[YMEP.Nu.lightEig_bounds]], [[YMEP.Nu.seesaw_bounds]].

**The hierarchy of the charged leptons does not give the neutrino hierarchy.** For $m_k\propto(N_k+\delta_k)^p$ with the lepton integers $(1+\delta_e,\,207,\,3481+\delta_\tau)$ the ratio $\Delta m^2_{21}/\Delta m^2_{31}$ is $0.059$ for $p=\tfrac12$, $0.0035$ for $p=1$ and $1.2\times10^{-5}$ for $p=2$, all outside the range $[0.0285,\,0.0306]$ allowed by the two measured $1\sigma$ splittings without the Super-Kamiokande atmospheric data ($[0.0288,\,0.0308]$ with them).

> **Formal verification:** [[YMEP.Nu.R_box_def]], [[YMEP.Nu.R_half]], [[YMEP.Nu.R_one]], [[YMEP.Nu.R_two]].

**The heavy block is the strand step.** A strand of length $n$ covered by cells of two kinds (length 1) and bonds (length 2) has $\mathrm{Pell}(n+1)$ tilings, with $\mathrm{Pell}(n+2)=2\,\mathrm{Pell}(n+1)+\mathrm{Pell}(n)$ (OEIS A000129); every tiling has total length $n$. The integer matrix $P=\begin{psmallmatrix}0&1\\1&2\end{psmallmatrix}$ is their transfer matrix,
$$P^{\,n+1}=\begin{pmatrix}\mathrm{Pell}(n)&\mathrm{Pell}(n+1)\\ \mathrm{Pell}(n+1)&\mathrm{Pell}(n+2)\end{pmatrix},\qquad P^{-1}=\begin{pmatrix}-2&1\\1&0\end{pmatrix},$$
acting on the counts of two consecutive lengths: the transfer space has dimension 2. Its eigenvalues are $\sigma=1+\sqrt2$ and $\tau=1-\sqrt2$, with $\sigma\tau=-1$ and $|\tau|=\sigma^{-1}$: the silver ratio, which the mesh companion derives from the same recurrence $(a,b)\mapsto(b,a+2b)$ and which is the inflation factor of the Ammann–Beenker tiling (arXiv:2308.07701).

> **Formal verification:** [[YMEP.Nu.card_tilings]], [[YMEP.Nu.tilings_size]], [[YMEP.Nu.pell_pow]], [[YMEP.Nu.pellInv_mul]], [[YMEP.Nu.sil_sq]], [[YMEP.Nu.sil'_sq]], [[YMEP.Nu.sil_mul]], [[YMEP.Nu.pell_eig_plus]], [[YMEP.Nu.pell_eig_minus]], [[mesh:ScorecardSilver.pell_step_native]], [[mesh:ScorecardSilver.pell_succ]].

**Isometric couplings.** The couplings of the three neutral states to the two-dimensional heavy space are a common strength $c$ times an orthogonal change of basis restricted to a plane, $C=c\,W E$ with $W^TW=1$. Then $C^TC=c^2\,\mathbb 1_2$; the orientation of $W$ is free and does not enter the masses (it is the mixing matrix).

> **Formal verification:** [[YMEP.Nu.embed_tight]], [[YMEP.Nu.orth_isometry]].

**The effective light spectrum.** At zero external energy, eliminating a heavy block of dimension 2 leaves a light $3\times3$ matrix $L=C\,S\,C^T$ of rank at most 2 (Guttman rank additivity, 1946; Haynsworth inertia additivity, 1968): the cross product of the columns of $C$ is a zero mode, $m_1=0$. If $C^TC=c^2\mathbb 1$ and $Se=s\,e$, then $L(Ce)=c^2s\,(Ce)$ with $Ce\neq0$ (the nonzero spectrum of $CSC^T$ is that of $S\,C^TC$). For the heavy block $\kappa P$, $S=-\kappa^{-1}P^{-1}$ and the eigenvalues of $L$ are
$$0,\qquad -\frac{c^2}{\kappa}(\sqrt2-1),\qquad +\frac{c^2}{\kappa}(\sqrt2+1).$$
With $s:=c^2/\kappa$: $m_1=0$, $m_2=s/\sigma$, $m_3=s\,\sigma$, so $m_2/m_3=\sigma^{-2}=(\sqrt2-1)^2$ and
$$\frac{\Delta m^2_{21}}{\Delta m^2_{31}}=\frac{m_2^2}{m_3^2}=\sigma^{-4}=17-12\sqrt2\in(0.0294371,\,0.0294373).$$
This lies inside the measured range, and for every $\Delta m^2_{31}$ in its $1\sigma$ range $\Delta m^2_{21}$ is in its $1\sigma$ range. A massless lightest state with the other two differing by the factor $\sigma^2=5.83$ is a normal ordering.

> **Formal verification:** [[YMEP.Nu.zero_mode]], [[YMEP.Nu.nonzero_mode]], [[YMEP.Nu.pellInv_plus]], [[YMEP.Nu.pellInv_minus]], [[YMEP.Nu.light_spectrum]], [[YMEP.Nu.pell_ratio]], [[YMEP.Nu.sqrt2_bounds]], [[YMEP.Nu.pell_ratio_bounds]], [[YMEP.Nu.pell_ratio_in_box]], [[YMEP.Nu.delta21_in_box]].

**The scale.** Postulate 5 assigns the dimensionless vertex amplitude $\alpha/(2\pi)$. Here $\alpha$ is a positive heat-kernel weight, not a unit-modulus holonomy or an angle; the vertex identification is separate from the charge-cost identity. Its normalization is the model's Schwinger term, $\delta_{\rm QED}\approx\alpha/2\pi$, and $\sigma_{e,\rm th}=(\alpha/2\pi)^2m_0$ is its square. Hence $c=(\alpha/2\pi)\,m_0$. In second-order elimination the numerator is the squared bare vertex amplitude and the denominator is the energy of the intermediate state ($H_{ca}(E-H_a)^{-1}H_{ac}$ with the spectrum of the eliminated block; Rayleigh–Schrödinger denominators are unperturbed excitation energies). The intermediate state excites one unit knot in each of the $d\times D=3\times11=33$ coordinates of the bond (the same mode counting as $K_F=\tfrac d2\xi$ in §6.4); the energy of a unit knot is the strand-equation mass $m(N{=}1)=m_0(1+\delta_e)=m_e=0.5110$ MeV (§6.5), so $\kappa=33\,m_0(1+\delta_e)$. Then
$$s=\frac{c^2}{\kappa}=\frac{(\alpha/2\pi)^2m_0}{33\,(1+\delta_e)}\in[2.0836,\,2.0845]\times10^{-8}\ \text{MeV},\qquad \delta_e=0.001120 .$$

> **Formal verification:** [[YMEP.Nu.dD_eq]], [[YMEP.Nu.schur_scale]], [[YMEP.Nu.schur_scale_e]], [[YMEP.Nu.scale_bounds]], [[YMEP.Nu.scale_bounds_tight]], [[YMEP.Nu.scaleE_bounds]], [[YMEP.BR.electron_delta]], [[YMEP.BR.electron_mass]], [[YMEP.MeshInt.bond_decomposition]], [[YMEP.SlipTerms.K_F_zero_point]], [[YMEP.AlphaParams.sigmaTh_alpha_bounds]].

**Result at leading Schur order.**

| state | mass (eV) | $m^2$ difference |
|---|---|---|
| $\nu_1$ | $0$ | — |
| $\nu_2$ | $s\,(\sqrt2-1)=0.00863$ | $\Delta m^2_{21}=7.45\times10^{-5}$ eV² |
| $\nu_3$ | $s\,(\sqrt2+1)=0.05031$ | $\Delta m^2_{31}=2.531\times10^{-3}$ eV² |

$\sum m_\nu=2\sqrt2\,s=0.0589$ eV. Measured (normal ordering, NuFIT 6.0, Esteban et al., JHEP 12 (2024) 216, Table 1): $\Delta m^2_{21}=(7.49\pm0.19)\times10^{-5}$ eV² in both variants of the analysis; $\Delta m^2_{31}=2.534\,{}^{+0.025}_{-0.023}\times10^{-3}$ eV² without the Super-Kamiokande atmospheric data and $2.513\,{}^{+0.021}_{-0.019}\times10^{-3}$ eV² with them (the variant in which normal ordering is the best fit). The prediction $\Delta m^2_{21}$ is at $-0.2\sigma$ in both; $\Delta m^2_{31}$ is at $-0.1\sigma$ without and at $+0.9\sigma$ with the Super-Kamiokande data: inside $1\sigma$ in both variants. For comparison, the DESI DR2 BAO/DR1 full-shape analysis quotes $\sum m_\nu<0.0642$ eV at 95% in its $\Lambda$CDM analysis with three degenerate neutrino states. This is a cosmology-dependent benchmark, not a hierarchy-independent laboratory limit. No absolute neutrino mass has been measured; the comparison is with the two splittings and with the bound.

**Accuracy of the elimination.** The eigenvalues above are exact for the zero-energy Schur complement $L=-C(\kappa P)^{-1}C^T$. They are the leading light masses of the full coupled system. Isometric coupling reduces its two massive channels to scalar seesaw problems with heavy-gap magnitudes $M_+=\kappa(1+\sqrt2)$ and $M_-=\kappa/(1+\sqrt2)$. A negative heavy eigenvalue changes the sign of the light eigenvalue, not its physical mass. In either channel the exact positive mass and its leading approximation are
$$\widehat m(M)=\frac{\sqrt{M^2+4c^2}-M}{2},\qquad m^{(0)}(M)=\frac{c^2}{M},\qquad M>0.$$
The checked error bounds are
$$0\le m^{(0)}-\widehat m\le\frac{c^4}{M^3},\qquad 0\le\frac{m^{(0)}-\widehat m}{m^{(0)}}\le\left(\frac cM\right)^2.$$
The worst channel has $M=M_-$, for which
$$\left(\frac c{M_-}\right)^2=\left[\frac{\alpha(1+\sqrt2)}{2\pi\,33(1+\delta_e)}\right]^2<8\times10^{-9}.$$
Thus $(1-8\times10^{-9})m_j^{(0)}\le\widehat m_j\le m_j^{(0)}$ for $j=2,3$. The massless mode remains exactly zero. The ratio $17-12\sqrt2$ is exact for the effective matrix; the exact coupled-system splitting ratio has a relative correction below $2\times10^{-8}$. None of the displayed mass digits or pulls changes. Using the full certified intervals, the corrected splittings obey
$$\widehat m_3^2\in(2.511,2.559)\times10^{-3}\ \mathrm{eV}^2\ \cap\ (2.494,2.534)\times10^{-3}\ \mathrm{eV}^2,$$
$$\widehat m_2^2\in(7.30,7.68)\times10^{-5}\ \mathrm{eV}^2.$$
They remain strictly within the $1\sigma$ intervals of both NuFIT variants; $\widehat m_2+\widehat m_3<0.0642$ eV also remains true. The theorem name `masses_dD_exact` refers to the specified scale formula and effective masses, not an exact diagonalization of the full coupled system.

> **Formal verification of the correction:** [[YMEP.Nu.seesaw_absolute_error]], [[YMEP.Nu.seesaw_relative_error]], [[YMEP.Nu.pell_expansion_bound]], [[YMEP.Nu.corrected_splittings_one_sigma]]; [[file:YMEP/NeutrinoApprox.lean]]. The last theorem combines the certified effective-mass intervals with the stated relative-error bounds.

> **Formal verification:** [[YMEP.Nu.masses_dD_exact]] (both variants of the table); with the bare unit $\kappa=33m_0$: [[YMEP.Nu.masses_dD]]; and for the earlier product form $(\alpha/2\pi)^2\,\alpha N_c\,m_0$ of the same size: [[YMEP.Nu.nu3_scale_candidate]], [[YMEP.Nu.nu3_scale_tight]], [[YMEP.Nu.masses_in_box]].


---

## 8. Antiparticles

**Mirror knot.** The mirror knot has $N\to-N$ (Postulate 4). Its mass equals that of the knot, $|{-N}+\delta(-N)|=|N+\delta(N)|$, if and only if
$$\delta(-N)=-\delta(N)\quad\text{or}\quad\delta(-N)=2N+\delta(N).$$
In §6 the magnitude $|N|$ denotes the positive knot complexity in the particle sector, so the positive-branch formula $\delta(|N|)$ is even as a literal function of $N$; the antiparticle convention reverses both the signed winding and the connection ($N\to-N$, $\delta\to-\delta$). On periodic modes, the reflection $Jf(\theta)=f(-\theta)$ obeys $JD_\delta J=-D_{-\delta}$. Reflection alone does not change the connection parameter; the identity compares the two specified operators. Geometric mirroring of the two-strand braid gives the same signed exponent change; it is distinct from merely reversing the orientation of both edges of a framed ribbon, which preserves their linking number. Thus the mass of the mirror knot equals the mass of the knot: the tabulated antiparticle rule is $m_0|{-N}+{-\delta}|=m_0|N+\delta|$ (the antiparticle offset is $-\delta$). This is the CPT statement (Yoon 2005 on the role of C): particle and antiparticle masses are equal for a CPT-invariant Hamiltonian (Lüders–Pauli theorem). In the sine-Gordon chain of §6.1 (Torrielli 2022) the soliton and the anti-soliton ($\varphi\to-\varphi$) have the same energy density, $\mathcal E(-\varphi,-\varphi')=\mathcal E(\varphi,\varphi')$, and charges $\pm1$.

The condition $N\delta(N)=0$ is the condition for equality when the literal offset of the knot is used for the mirror: it holds only for the anchored cells ($\delta=0$). The antiparticle column of Table 4 therefore uses the rule $\delta_{\rm anti}=-\delta$; with the literal $\delta(|N|)$ the mirror mass would differ from the particle mass for every row with $\delta\neq0$.

For the self-conjugate Z and Higgs, the signed configurations are identified with a single physical state; the mass identity alone does not establish this state identification.

**Table 4 (antiparticles).** $N_{\rm anti}=-N$ (charm: $-2\cdot1247$) and $\delta_{\rm anti}=-\delta$; the mass is $m_0|N_{\rm anti}+\delta_{\rm anti}|=m_0|N+\delta|$, equal to the entry of Table 3.

| particle | $N_{\rm anti}$ | $\delta_{\rm anti}$ | $m_{\rm anti}$ (MeV) |
|---|---|---|---|
| positron | $-1$ | $-0.001120$ | $0.5110$ |
| antimuon | $-207$ | $0$ | $105.6583$ |
| antitau | $-3481$ | $-0.266476$ | $1776.9310$ |
| anti-up | $-5$ | $+0.772425$ | $2.1579$ |
| anti-down | $-9$ | $-0.214224$ | $4.7032$ |
| anti-strange | $-183$ | $-0.147913$ | $93.4836$ |
| anti-charm | $-2494$ | $0$ | $1273.0040$ |
| anti-bottom | $-8195$ | $-0.390594$ | $4183.1454$ |
| anti-top | $-338091$ | $+0.294124$ | $172570.4925$ |
| $W^-$ | $-157455$ | $+0.721559$ | $80368.8534$ |
| $Z$ (self-conjugate) | $-178651$ | $+0.423256$ | $91188.0081$ |
| Higgs (self-conjugate) | $-245109$ | $-0.426336$ | $125110.3733$ |

> **Formal verification:** [[YMEP.Mirror.mirror_mass_iff]], [[YMEP.Mirror.deltaFree_neg_arg]], [[YMEP.Mirror.even_slip_mirror_iff]], [[YMEP.Mirror.even_slip_mirror_ne]], [[YMEP.Mirror.anti_table_rule]], [[YMEP.Mirror.sgEnergyDensity_neg]], [[YMEP.Strand.strandMass_anti]], [[YMEP.PreDraft.table4_N_anti]], [[YMEP.V2Checks.t4_rule]], [[YMEP.V2Checks.t4_literal_free_differs]].

---

## 9. Statistics

All statistics compare the 12 predicted masses of Table 3 with the measured ones; the derivation of §§2–6 uses no measured mass, and the number of integers selected by the data is stated explicitly (§9.1).

### 9.1 Fixed and selected choices

The eight integers selected in this comparison use measured masses. The formulas also specify sector choices, endpoint tensions and the $\mathbb{Z}_3$ cyclic family structure (from which $\varphi=2/9$ is prescribed in §7.1); these structural prescriptions must be distinguished from parameters fitted during the final mass comparison. Once the raw circulant has fixed $207$ (§7.1), the continuous quantities ($m_0$, $\xi$, $\varphi_{\rm Zak}$, $\varphi_{\rm geom}$, $K_F$, $A_F$, $\delta_e$, $R^*$) are specified by $\alpha$, $G$, the mesh integers and the stated phase/normalization prescriptions.

| | rows | count |
|---|---|---|
| **fixed** by the derivation | electron ($N=1$), muon ($207$), tau ($3481$), up ($N_c/2=5$) | 4 |
| **selected** by maximum likelihood | down, strange, charm, bottom, top, $W$, $Z$, Higgs | 8 |

> **Formal verification:** [[YMEP.Stats14.fixed_count]], [[YMEP.Rows12.selected_count12]], [[YMEP.Rows12.rows12_card]], [[YMEP.Stats14.up_N_fixed]].

### 9.2 Diagonal discrepancy and information-criterion proxies

With a diagonal covariance, $k=0$ fitted continuous parameters and $n$ rows, $\chi^2=\sum z_i^2$. For the 12 rows of Table 3, $\chi^2=0.017474$. Define the arithmetic BIC proxy against a saturated comparison with $k_{\rm null}$ formal parameters by $\mathrm{BF}_{10}=n^{(k_{\rm null}-k)/2}e^{-\chi^2/2}$, and $2\ln\mathrm{BF}=-\Delta\mathrm{BIC}$. The standard Akaike criterion against the saturated null ($k_{\rm null}=n=12$, $\chi^2_{\rm null}=0$) is $\Delta\mathrm{AIC} = \mathrm{AIC}_{\rm model} - \mathrm{AIC}_{\rm null} = \chi^2 + 2k - 2n$. For models with $n > k + 1$, the small-sample corrected criterion is $\mathrm{AICc}=\chi^2+2k+2k(k+1)/(n-k-1)$ (Hurvich–Tsai 1989, ref. 85).

**Table 5.** Arithmetic information-criterion diagnostics under a diagonal-error convention. The last numeric column is a BIC proxy, not a computed joint model evidence.

| benchmark | $n$ | $k$ | $k_{\rm null}$ | $\chi^2$ | $\Delta$AIC | $\Delta$BIC | BIC proxy | proxy tier |
|---|---|---|---|---|---|---|---|---|
| A: continuous ($k=0$) | 12 | 0 | 12 | $0.017474$ | $-23.982526$ | $-29.80$ | $2.959\times10^6$–$2.986\times10^6$ | decisive |
| B: 1-parameter penalty ($k=1$) | 12 | 1 | 12 | $0.017474$ | $-21.982526$ | $-27.32$ | $8.54\times10^5$–$8.62\times10^5$ | decisive |
| C: 8 ML integers penalized ($k=8$) | 12 | 8 | 12 | $0.017474$ | $-7.982526$ | $-9.92$ | $142$–$144$ | strong |

**Statistical convention and small-sample corrections.**
1. *Akaike Criterion (AIC vs. AICc).* For the model with $k=0$, the Hurvich–Tsai (1989) small-sample correction $\frac{2k(k+1)}{n-k-1}$ vanishes identically ($0/11 = 0$), so $\mathrm{AICc}_{\rm model} = \mathrm{AIC}_{\rm model} = 0.017474$. However, for the saturated null model ($k_{\rm null} = 12$), the small-sample denominator $n - k_{\rm null} - 1 = 12 - 12 - 1 = -1$ is strictly negative and outside the mathematical domain of validity ($n > k+1$). Consequently, small-sample AICc cannot be formally evaluated for saturated null models; the comparison is rigorously stated under standard $\Delta\mathrm{AIC} = \chi^2 + 2k - 2k_{\rm null}$, giving $-23.98$ for $k=0$ and $-7.98$ for $k=8$.
2. *Discrete integer accounting.* Benchmark A counts continuous fitted parameters only ($k=0$), yielding the proxy $\mathrm{BF}_{10}\approx3.0\times10^6$. Assigning one effective parameter to each selected integer is benchmark C ($k=8$); it is not a bound on the actual assignment-search penalty. Under that convention, the parameter difference drops to $\Delta k = 12 - 8 = 4$. The resulting proxy is $\mathrm{BF}_{10} \approx 12^2 e^{-\chi^2/2} \approx 143$ ($2\ln\mathrm{BF} \approx 9.92$). The cited Lean classifier calls $142$–$144$ strong, below its decisive threshold $150$. The tier names follow the Kass–Raftery scale (ref. 20) and apply to the proxy arithmetic only. Section 9.4 provides separate conditional single-row/equal-spacing calculations, not a fully marginalized evidence for this model.

These values are descriptive benchmarks. Schwarz's BIC derivation is a regular large-sample asymptotic argument (ref. 83); its validity is not established for twelve heterogeneous correlated rows, a saturated comparison, and discrete assignment search. The diagonal sum is not the joint Gaussian quadratic of §9.3, and likelihood determinants cannot in general be cancelled between different covariances. Benchmark B changes only the penalty: no scale optimization has been performed for that row. Actual evidence needs normalized likelihoods and explicit priors over all selected assignments, the shared scale, and structural choices. The formal theorem names certify the arithmetic under definitions, not these statistical prerequisites.

> **Formal verification:** [[YMEP.ModelSelection.bf_formula]], [[YMEP.ModelSelection.exp_neg_half_bounds]], [[YMEP.ModelSelection.bf_bounds_chi2_le_one]], [[YMEP.StatsV2.log_bf_eq]], [[YMEP.StatsV2.ln12_bounds]], [[YMEP.StatsV2.rowA_dAICc]], [[YMEP.StatsV2.rowA_dBIC]], [[YMEP.StatsV2.rowA_bf]], [[YMEP.StatsV2.rowB_dAIC]], [[YMEP.StatsV2.rowB_dAICc]], [[YMEP.StatsV2.rowB_dBIC]], [[YMEP.StatsV2.rowB_bf]], [[YMEP.StatsV2.rowC_dAIC]], [[YMEP.StatsV2.rowC_dBIC]], [[YMEP.StatsV2.rowC_bf]], [[YMEP.StatsV2.interp_decisive_rowA]], [[YMEP.StatsV2.interp_decisive_rowB]], [[YMEP.StatsV2.interp_strong_rowC]], [[YMEP.ScanC.check_ok_iff]], [[YMEP.M0.bf_v17]], [[YMEP.ContextData.residuals_chi2]], [[YMEP.ContextData.residuals_small]].

### 9.3 Common-mode covariance

All predictions scale with $m_0$, so the uncertainty of $m_0$ is one common-mode error. Let $r_i=m_{{\rm pred},i}-m_{{\rm meas},i}$, $D_i$ the independent variances (measurement uncertainty squared; for the electron added in quadrature with $\sigma_{\rm th}$) and $v_i=\sigma_{m_0}N_i$ with $\sigma_{m_0}/m_0=\tfrac12\,\delta G/G=1.1237\times10^{-5}$. This is the leading-integer approximation to the exact scale response $v_i=(\sigma_{m_0}/m_0)m_{{\rm pred},i}$; for a breather $N_i$ denotes its total $2N$ count. The quoted Lean bound uses the leading-integer response. The covariance is $C=D+vv^{T}$. Fits with a shared normalization error of this kind require care (D'Agostini 1994, ref. 9); here the covariance is only evaluated, not used to fit a scale. By the Sherman–Morrison formula
$$\chi^2_{\rm cov}=r^{T}C^{-1}r=\sum_i\frac{r_i^2}{D_i}-\frac{\bigl(\sum_i v_ir_i/D_i\bigr)^2}{1+\sum_i v_i^2/D_i}.$$
This equals the minimum over a single global nuisance scale parameter $\lambda$ with unit Gaussian prior (a Gaussian-penalized profile objective for the common-mode scale $m_0$), and never exceeds the unprofiled diagonal sum $\sum r_i^2/D_i$. For the 12 certified rows, Lean certifies:
$$0.11\le\chi^2_{\rm cov}\le0.16 .$$

**Marginal pulls and multivariate distance.** Table 3 uses marginal variances $D_i+v_i^2$ with the same leading-integer approximation. Its diagonal sum is approximately $0.01747412$ and all unrounded $|z_i|<0.10$. The joint rank-1 quadratic instead lies in $[0.11,0.16]$ because one shared scale displacement cannot move each row independently. Its square root is the Mahalanobis radius
$$d_C=\sqrt{\chi^2_{\rm cov}}\le0.40.$$
This radius is not a one-dimensional Gaussian significance or simultaneous one-sigma coverage. A chi-square tail calibration requires a justified sampling law and treatment of data-selected assignments (ref. 84); no joint p-value is inferred here. The exact scale derivative would use $v_i=(\sigma_{m_0}/m_0)m_{{\rm pred},i}$; the quoted Lean certificate is for the stated leading-integer response, not that exact replacement.

> **Formal verification:** [[YMEP.Stats14.sherman_morrison_chi2]], [[YMEP.Stats14.chi2_cov_le]], [[YMEP.CovChi2.Fp_eq]], [[YMEP.CovChi2.chi2_le_Fp]], [[YMEP.CovChi2.chi2_eq_Fp_opt]], [[YMEP.CovChi2.lower_of_forall]], [[YMEP.CovChi2.chi2_box]], [[YMEP.CovPhys.relQ_bounds]], [[YMEP.CovPhys.rest_from_z]], [[YMEP.CovPhys.unc0_val]], [[YMEP.CovPhys.sth_pos]], [[YMEP.CovPhys.sth_le_sD0]], [[YMEP.CovPhys.sD0_le]], [[YMEP.CovPhys.rho_e_bounds]], [[YMEP.CovPhys.r_e_bounds]], [[YMEP.CovPhys.muon_row]], [[YMEP.CovPhys.rho_le]], [[YMEP.CovPhys.rest_q]], [[YMEP.CovPhys.row_tau]], [[YMEP.CovPhys.row_u]], [[YMEP.CovPhys.row_d]], [[YMEP.CovPhys.row_s]], [[YMEP.CovPhys.row_c]], [[YMEP.CovPhys.row_b]], [[YMEP.CovPhys.row_t]], [[YMEP.CovPhys.row_W]], [[YMEP.CovPhys.row_Z]], [[YMEP.CovPhys.row_H]], [[YMEP.CovChi2.chi2_box]], [[YMEP.CovPhys.cov_chi2_certified]], [[YMEP.Rows12.chi2_box12]], [[YMEP.Rows12.cov_chi2_certified12]].

### 9.3.1 Normalized joint evidence with a shared scale and alternative assignments

The Gaussian common-mode model admits an exact normalized predictive density (Bridle et al. 2002, ref. 89). Let a complete alternative $A$ specify its integer assignments, branches, endpoints and sectors. Write $\mu_{Ai}$ for its predicted masses, $D_{Ai}>0$ for its independent variances, and $v_{Ai}$ for its common-scale response. With one standardized displacement $\lambda\sim N(0,1)$, the normalized conditional and marginalized densities are
$$p_A(y\mid\lambda)=\prod_{i=1}^n\frac{\exp[-(y_i-\mu_{Ai}-\lambda v_{Ai})^2/(2D_{Ai})]}{\sqrt{2\pi D_{Ai}}},\qquad p_A(y)=\int_{\mathbb R}\frac{e^{-\lambda^2/2}}{\sqrt{2\pi}}p_A(y\mid\lambda)\,d\lambda.$$
Put $u_{Ai}=(y_i-\mu_{Ai})/\sqrt{D_{Ai}}$, $\rho_{Ai}=v_{Ai}/\sqrt{D_{Ai}}$, and $P_A=1+\sum_i\rho_{Ai}^2$. Actual integration of the completed square, including its normalizers, gives
$$p_A(y)=\left[\prod_{i=1}^n(2\pi D_{Ai})^{-1/2}\right]P_A^{-1/2}\exp\left[-\frac12\left(\sum_i u_{Ai}^2-\frac{(\sum_i\rho_{Ai}u_{Ai})^2}{P_A}\right)\right].$$
The quadratic is the one in §9.3; reversing the entire residual vector leaves it unchanged. The determinant factor $P_A^{-1/2}$ and the measurement-density normalizers are part of this result. Joint integrability and the exchange of the data and scale integrals are proved, giving $\int_{\mathbb R^n}p_A(y)\,dy=1$ for every alternative.

For a specified probability law $\pi_A\ge0$, $\sum_A\pi_A=1$, the normalized joint evidence functional is
$$Z(y)=\sum_A\pi_Ap_A(y),\qquad \int_{\mathbb R^n}Z(y)\,dy=1.$$
The summation theorem covers both finite and countably infinite sets of complete alternatives. With common experimental variances, $p_A(y)\le\prod_i(2\pi D_i)^{-1/2}$ uniformly in $A$, so a proper prior gives a convergent sum at every data vector, including an assignment space containing all positive odd winding labels. For $M$ equally weighted complete alternatives the evidence is their average, $M^{-1}\sum_Ap_A(y)$, and cannot exceed the largest component density. Thus assignment accounting enters through the probability law itself (MacKay, ref. 90).

This supplies the normalized mathematical functional for the linearized Gaussian common-scale model. A numerical model evidence requires specifying the probability law over the allowed integer and structural alternatives; a numerical Bayes factor also requires the comparison model's normalized density. The maximum-likelihood choices of Table 3 do not specify those laws. Consequently the reported BIC proxies remain the arithmetic diagnostics of §9.2. The scale prior here is the Gaussian common-mode approximation already used in §9.3; it is not an exact nonlinear propagation of a positive $G$-distribution through $m_0\propto G^{-1/2}$.

> **Formal verification:** [[YMEP.JointEvidence.scalePrior_normalized]], [[YMEP.JointEvidence.measurementDensity_normalized]], [[YMEP.JointEvidence.conditionalDensity_normalized]], [[YMEP.JointEvidence.scale_data_integrable]], [[YMEP.JointEvidence.predictiveDensity_normalized]], [[YMEP.JointEvidence.gaussian_marginal]], [[YMEP.JointEvidence.predictiveDensity_formula]], [[YMEP.JointEvidence.normalizedEvidence_nonneg]], [[YMEP.JointEvidence.normalizedEvidence_integrable]], [[YMEP.JointEvidence.normalizedEvidence_integral_one]], [[YMEP.JointEvidence.normalizedEvidence_formula]], [[YMEP.JointEvidence.countableEvidence_integral_one]], [[YMEP.JointEvidence.countableEvidence_summable]], [[YMEP.JointEvidence.uniform_assignment_average]], [[YMEP.JointEvidence.mixture_le_best]].

### 9.4 The null model

The null hypothesis: the residual of a measured mass against the nearest line is uniform on a cell of width $d=2m_0=1.020853$ MeV (the line spacing; $d\in[1.020853,1.0208534]$). For a row whose integer is **fixed**, the Bayes factor of the line model against this null is the Gaussian likelihood at the prediction over the uniform density of the cell,
$$\mathrm{BF}=\frac{d}{\sqrt{2\pi}\,\sigma_{\rm eff}}\,e^{-z^2/2}.$$
For a periodic **equal-spacing mixture diagnostic**, wrap the mass coordinate onto one cell and compare the wrapped Gaussian density with the uniform density. The resulting factor is the lattice sum $\frac{d}{\sqrt{2\pi}\sigma}\sum_N e^{-(x-Nd)^2/2\sigma^2}$. By Poisson summation (the Jacobi theta-function identity $\sum_{m}e^{-\pi(y-m)^2/t}=\sqrt t\,\theta(y,it)$),
$$\sum_{N}e^{-(y-N)^2/2s^2}=\sqrt{2\pi}\,s\sum_{k\in\mathbb Z}e^{-2\pi^2k^2s^2}\cos(2\pi k y),\qquad s=\frac\sigma d,$$
so the wrapped-mixture factor is $\Theta(y,s)=1+2\sum_{k\ge1}e^{-2\pi^2k^2s^2}\cos(2\pi ky)$. For $s=\sigma/d\ge\tfrac12$ one has $|\Theta-1|\le0.016$: **a dense row contributes little discrimination in this periodic diagnostic**. Summing line likelihoods is a mixture operation, not the maximum-likelihood selection rule of §7.2. A proper assignment prior on a finite physical spectrum also requires its support, normalization and edge terms. The rows strange, charm, bottom, top, $W$, $Z$, Higgs are dense, so the equal-spacing approximation gives factors within $0.016$ of unity, rather than exactly unity. The five narrow-error rows give the following single-line factors. Four have fixed integers; down is selected (§9.1), so its entry is a conditional nearest-line factor, not an independently fixed prediction:

| row | $\mathrm{BF}$ (certified range) |
|---|---|
| electron | $7.01\times10^4$–$7.06\times10^4$ |
| muon | $342.4$–$343.1$ |
| tau | $4.417$–$4.419$ |
| up | $5.815$–$5.819$ |
| down | $5.811$–$5.819$ |
| product | $3.58\times10^9$–$3.63\times10^9$ |

> **Formal verification:** [[YMEP.Stats14.poisson_gauss]], [[YMEP.Stats14.exp_neg_49]], [[YMEP.Stats14.thetaBF_dense]], [[YMEP.Stats14.dense_rows]], [[YMEP.NullFactors.sqrt2pi_bounds]], [[YMEP.NullFactors.bf_bounds]], [[YMEP.NullFactors.d_bounds]], [[YMEP.NullFactors.sigma_enc]], [[YMEP.NullFactors.bf_row]], [[YMEP.NullFactors.bf_e]], [[YMEP.NullFactors.bf_mu]], [[YMEP.NullFactors.bf_tau]], [[YMEP.NullFactors.bf_u]], [[YMEP.NullFactors.bf_d]], [[YMEP.NullFactors.alpha_ratio_bounds]], [[YMEP.NullFactors.sth_bounds]], [[YMEP.NullFactors.sigma_e_enc]], [[YMEP.NullFactors.bf_product]].

The product in the table is conditional on the single-line likelihoods and their diagonal errors. It does not marginalize the common $G$ uncertainty. In addition, the Poisson-summation identity is exact for equally spaced lines, whereas the full slips produce a nonuniform spectrum. Charm has spacing $4m_0$ between odd constituent labels. Consequently the displayed product is not a joint Bayes factor for the complete model; a joint analysis would integrate the shared scale and sum over the allowed assignments with specified priors.

### 9.5 Bootstrap

For a parametric bootstrap draw $m^{(b)}=m+\sigma\varepsilon$, the pull statistic $((m+\sigma\varepsilon)-m)/\sigma$ is the draw $\varepsilon$ itself, and the draw lies inside the one-sigma band, $|\sigma\varepsilon|\le\sigma$, if and only if $|\varepsilon|\le1$. The bootstrap $p$-value $\mathrm{exceed}/n_{\rm boot}$ is at most $1$.

> **Formal verification:** [[YMEP.ModelSelection.bootstrap_stat_eq_draw]], [[YMEP.ModelSelection.bootstrap_inside_iff]], [[YMEP.Rng.bootstrap_p_le_one]], [[YMEP.Rng.gammaQ_nonpos_arg]].

### 9.6 Neutrino splittings

The two mass-squared differences of §7.5 are predicted without a free parameter once $\alpha$, $m_0$, $\delta_e$ and the integers are given: $\Delta m^2_{21}=7.45\times10^{-5}$ eV² against $(7.49\pm0.19)\times10^{-5}$ (pull $-0.2\sigma$) and $\Delta m^2_{31}=2.531\times10^{-3}$ eV² against $2.534\,{}^{+0.025}_{-0.023}\times10^{-3}$ without the Super-Kamiokande atmospheric data (pull $-0.1\sigma$) and against $2.513\,{}^{+0.021}_{-0.019}\times10^{-3}$ with them (pull $+0.9\sigma$). The ratio $17-12\sqrt2=0.029437$ is inside the range $[0.028527,\,0.030585]$ of the measured $1\sigma$ splittings without the Super-Kamiokande data, and inside $[0.028808,\,0.030794]$ with them, $m_1=0$, and $\sum m_\nu=0.0589$ eV is below the cosmological bound. These two data points are not part of the 12-row $\chi^2$ above, whose rows are absolute masses.

> **Formal verification:** [[YMEP.Nu.masses_dD_exact]], [[YMEP.Nu.pell_ratio_in_box]], [[YMEP.Nu.delta21_in_box]].

### 9.7 The 2025 PDG update

The summary tables of the 2025 PDG update (leptons, quarks, gauge and Higgs bosons) give the electron $0.51099895000(15)$ MeV, tau $1776.93(9)$ MeV, $u$ $2.16(7)$, $d$ $4.70(7)$, $s$ $93.5(8)$ MeV, $c$ $1.2730(46)$, $b$ $4.183(7)$ GeV, $W$ $80.3692(133)$, $Z$ $91.1880(20)$ GeV, unchanged from the inputs of Table 3, and three changed values: muon $105.6583755(23)$ MeV, top $172.56\pm0.31$ GeV, Higgs $125.20\pm0.11$ GeV. With these the pulls are

| row | 2025 value | $z$ |
|---|---|---|
| muon | $105.6583755\pm0.0000023$ MeV | $-0.057$ |
| top | $172.56\pm0.31$ GeV | $+0.034$ |
| Higgs | $125.20\pm0.11$ GeV | $-0.815$ |

and the other nine pulls are those of Table 3. All twelve pulls are inside $1\sigma$; the largest is the Higgs. This is a **fixed-assignment** test: the integers of Table 3 are held fixed and only the measured values change. Re-applying the maximum-likelihood rule of §7.2 to the 2025 central values would select different integers for the two dense rows, $N_H=245285$ ($m=125199.7523$ MeV, $z=-0.0023$) and $N_t=338071$ ($m=172560.2312$ MeV, $z=+0.0007$). The masses of these two lines and the bound $|z|\le0.003$ on their pulls are Lean-certified ([[YMEP.Audit4.H2025_mass]], [[YMEP.Audit4.H2025_z]], [[YMEP.Audit4.t2025_mass]], [[YMEP.Audit4.t2025_z]]), and each is certified to be the nearest line in the same search family as the Table 3 identifications ([[YMEP.Audit4.id_Higgs2025]], [[YMEP.Audit4.id_top2025]]). Holding the Table 3 integers fixed is therefore the stricter comparison. The Higgs and top rows have $\sigma\gg2m_0$ (dense rows, §9.4): their Table 3 integers remain inside the candidate windows of §7.2 for the 2025 values (the distance of the line from the central value is $89.6$ MeV against $\sigma=110$ MeV for the Higgs, $10.5$ MeV against $310$ MeV for the top). With the 2025 values and the fixed assignment, $\chi^2\in[0.67,\,0.70]$, the arithmetic BIC proxy $\mathrm{BF}_{10}\in[1.9,\,2.3]\times10^6$ for $(n,k,k_{\rm null})=(12,0,12)$, $\Delta\mathrm{AIC}=\chi^2-24\in[-23.33,-23.30]$ and $\Delta\mathrm{BIC}\in[-29.16,-29.11]$; for the one-parameter penalty benchmark $\Delta\mathrm{AIC}=\chi^2-22\in[-21.33,-21.30]$ and $\Delta\mathrm{BIC}\in[-26.68,-26.62]$.

> **Formal verification:** [[YMEP.PDG2025.muon_z2025]], [[YMEP.PDG2025.top_z2025]], [[YMEP.PDG2025.Higgs_z2025]], [[YMEP.PDG2025.all_within_one_sigma]], [[YMEP.PDG2025.chi2_pdg2025]], [[YMEP.PDG2025.bf_pdg2025]], [[YMEP.PDG2025.dAIC_A]], [[YMEP.PDG2025.dAIC_B]], [[YMEP.PDG2025.dBIC_A]], [[YMEP.PDG2025.dBIC_B]].

---

## 10. Ghost masses

**Unoccupied sectors.** The unoccupied admissible knot sectors predict candidate particles at the masses $m(N)$ of §6, including those listed below. These are conditional mass predictions: the spectrum assigns a mass to a knot configuration but does not require a particle to exist in every admissible sector. Physical realization depends on whether the dynamics permit that configuration to form and remain stable beyond the sector-level criterion of §5. The mass formula alone does not settle these formation and stability requirements. Thus a sector can have a predicted particle mass without a corresponding particle being physically realized.

The printed list of such unoccupied sectors is the set of odd $N<90$ that are not Pauli composites of the occupied sectors $\{1,5,9\}$ ($15=1+5+9$ is a composite, so $15$ is excluded): the rule "odd $N<90$ not occupied" has $42$ elements, the list has $41$, and the list is that set without $15$.

Here “ghost” means an unassigned spectrum line, not a negative-norm gauge ghost. Observable production, lifetime and interactions require further physical specification.

**Certified masses.** For the unoccupied sectors $N=3,7,11,13,17$ the FREE-class masses on the fermion branch ($\delta_{\rm sector}=0$) are

| $N$ | $m(N)$ (MeV) |
|---|---|
| 3 | $1.55597$ |
| 7 | $3.65782$ |
| 11 | $5.74534$ |
| 13 | $6.78467$ |
| 17 | $8.85638$ |

(Displayed values are nearest roundings of the central values. The Lean theorems enclose each mass within $\pm5\times10^{-5}$ MeV of the stated centres at central inputs; for $N=13$ the certificate's centre is $6.78468$ and the central value is $6.7846747$.) $N=3$ lies between the electron and the up quark and $N=7$ between the up and the down quark; $N=11,13,17$ lie between the down quark and the strange quark. For comparison, the alternative values $1.63,3.73,5.73,6.74$ MeV are not reproduced by any of the tensions $\xi\in\{\alpha(1-\alpha\pi\cos^2\frac\pi{10}),\alpha(1-\alpha\pi),\alpha,0.0071\}$, with or without $\varphi_{\rm Zak}$, and are not used in the spectrum table.

> **Formal verification:** [[YMEP.Ghost.ghostList_odd]], [[YMEP.Ghost.ghostList_unoccupied]], [[YMEP.Ghost.ghostList_disjoint_occupied]], [[YMEP.Ghost.ghostList_length]], [[YMEP.Ghost.ghost_3_mass]], [[YMEP.Ghost.ghost_7_mass]], [[YMEP.Ghost.ghost_11_mass]], [[YMEP.Ghost.ghost_13_mass]], [[YMEP.Ghost.ghost_17_mass]], [[YMEP.Ghost.ghost_between_3]], [[YMEP.Ghost.ghost_between_7]], [[YMEP.Ghost.ghost_between_11_13_17]], [[YMEP.Ghost.table6_disagrees]], [[YMEP.ParticleN.ghostRule_card]], [[YMEP.ParticleN.fifteen_mem_ghostRule]], [[YMEP.ParticleN.ghostList_eq_rule_erase]], [[YMEP.ParticleN.locked_same_class]], [[YMEP.ParticleN.pauliSums_odd]], [[YMEP.ParticleN.ghostList_eq_pauli_rule]], [[YMEP.ParticleN.fifteen_composite]], [[YMEP.Tpcm.ghostList_eq]], [[YMEP.Tpcm.ghostList_length]].

### 10.1 Winding sectors and framed configurations

A winding label fixes a sector; it does not specify every framed internal configuration within that sector. To distinguish those data, consider a relative internal holonomy in the same $SU(2)_k$ family used in §6.3. At level $k=N_c=10$, the integrable labels and conformal weights are
$$j=\frac r2,\quad r=0,\ldots,10,\qquad h_r=\frac{j(j+1)}{k+2}=\frac{r(r+2)}{48}.$$
A unit ribbon twist acts by the relative phase $\theta_r=e^{2\pi i h_r}$; an integer framing change $f$ acts by $\theta_r^f$ (Balasubramanian et al., eqs. (9), (16), ref. 59; Alvarez and Labastida, ref. 60). The common overall phase cancels in this relative holonomy. Write
$$w_r=\frac{r(r+2)\bmod48}{48},\qquad \theta_r=e^{2\pi i w_r},$$
using the fractional representative at a fixed longitudinal branch. Integer changes of the phase lift relabel that longitudinal branch. The internal representation label $j$ is not an assignment of the particle's four-dimensional spin.

**Configuration hypothesis.** Suppose this relative holonomy is a physical boundary datum of a framed knot, entering the same cyclic quantization condition as the sector phase of §6.4. This specifies an additional configuration family for the unoccupied sectors. A change of framing convention in a calculation, by itself, does not change a physical mass. With $q$ the effective longitudinal index and $\delta_B(N)$ the existing boson-branch slip, the boundary condition is
$$e^{2\pi i(q-N-\delta_B(N))}=\theta_r^f.$$
The exponential equation fixes $q$ only modulo an integer. Choosing the lift with no additional longitudinal relabelling, continuous in the lifted framing parameter from $f=0$, gives
$$q=N+\delta_B(N)+fw_r,\qquad m_{\rm cfg}(N,r,f)=m_0\left|N+\delta_B(N)+fw_r\right|.$$
Equivalently, the sector phase becomes $\varphi_{\rm geom}+2\pi fw_r$, and
$$(\varphi_{\rm geom}+2\pi fw_r)/(2\pi)=\varphi_{\rm geom}/(2\pi)+fw_r.$$
Thus only a dimensionless boundary phase is added; the mass unit and the slip terms of §6 are retained. The case $f=0$ is exactly the existing mass formula. In the minimal family $f\in\{-1,0,+1\}$, all eleven internal labels are included. No continuous mass correction is determined from the experimental comparison.

> **Formal verification:** [[file:YMEP/GhostConfigurations.lean]], [[YMEP.GhostCfg.weight_table]], [[YMEP.GhostCfg.weight_range]], [[YMEP.GhostCfg.raw_weight_wzw]], [[YMEP.GhostCfg.raw_weight_lift]], [[YMEP.GhostCfg.whole_turn_holonomy]], [[YMEP.GhostCfg.boundary_shift]], [[YMEP.GhostCfg.boundary_quantization]], [[YMEP.GhostCfg.configured_holonomy]], [[YMEP.GhostCfg.zero_framing]].

### 10.2 The $N=33$ configuration family

The label $N=33$ belongs to the unoccupied list. Because the comparison below concerns a vector-boson candidate, this family is evaluated on the boson branch ($\delta_{\rm sector,B}=-3/(8\pi)$). This sector choice is part of the configuration hypothesis. Evaluating the existing terms gives
$$\delta_{\rm vertex}(33)=-0.057050971,\qquad \delta_{\rm Friedel}(33)=0.536417718,\qquad \delta_{\rm sector,B}=-\frac3{8\pi}=-0.119366207.$$
Consequently,
$$m_B(33)=m_0\left(33-0.057050971+0.536417718-0.119366207\right)=17.027831951\ {\rm MeV}.$$
The complete minimal configuration family follows by adding $fm_0w_r$ on this positive branch. Repeated fractional weights are grouped below; the $f=0$ column is the common value above.

| Internal label $r$ | $w_r$ | $m_{\rm cfg}(33,r,-1)$ (MeV) | $m_{\rm cfg}(33,r,+1)$ (MeV) |
|---|---|---|---|
| $0,6$ | $0$ | $17.027832$ | $17.027832$ |
| $1,9$ | $1/16$ | $16.995930$ | $17.059734$ |
| $2$ | $1/6$ | $16.942761$ | $17.112903$ |
| $3,7$ | $5/16$ | $16.868324$ | $17.187340$ |
| $4,10$ | $1/2$ | $16.772619$ | $17.283045$ |
| $5$ | $35/48$ | $16.655646$ | $17.400018$ |
| $8$ | $2/3$ | $16.687548$ | $17.368116$ |

In particular, $r=3$ has $j=3/2$ and $h_r=w_r=5/16$; $r=7$ has the same relative twist modulo one. A negative unit twist gives the explicit calculation
$$m_{\rm cfg}(33,3,-1)=m_B(33)-\frac5{16}m_0=17.027831951-0.159508315=16.868323636\ {\rm MeV}.$$
Lean encloses the baseline within $17.027832\pm10^{-6}$ MeV and the latter configuration within $16.868324\pm2\times10^{-6}$ MeV at the central inputs. These are computational enclosures, not experimental standard errors. Propagating §4.6 gives $\sigma_{m_{\rm cfg}}=m_{\rm cfg}\sigma_G/(2G)\simeq0.000190$ MeV; no numerical uncertainty is assigned here to the physical configuration hypothesis.

> **Formal verification:** [[YMEP.GhostCfg.thirty_three_unoccupied]], [[YMEP.GhostCfg.baseline33_mass]], [[YMEP.GhostCfg.framed33_mass]], [[YMEP.GhostCfg.matching_weights]], [[YMEP.GhostCfg.config33_linear]], [[YMEP.GhostCfg.mass_unit_enclosure]].

### 10.3 Conditional comparison with X17

The ATOMKI $^{12}{\rm C}$ analysis reports an excess interpreted as a boson of mass $17.03\pm0.11_{\rm stat}\pm0.20_{\rm sys}$ MeV (ref. 61). PADME's scan has its strongest excess near $16.90$ MeV, with global significance about $1.8\sigma$ (ref. 62). A combined analysis quotes $16.88\pm0.05$ MeV (ref. 63), while MEG II reports no significant signal and bounds on the production branching ratios (ref. 64).

For the specified negative-twist configuration, the comparison is
$$z_{\rm combined}=\frac{16.868323636-16.88}{0.05}=-0.234,\qquad z_{\rm C}=\frac{16.868323636-17.03}{\sqrt{0.11^2+0.20^2}}=-0.708.$$
The independent statistical and systematic standard errors are combined in quadrature; including the much smaller propagated uncertainty of $G$ does not change the displayed pulls. Both comparisons are within $1\sigma$. By contrast, the $f=0$ value is $2.96\sigma$ above the combined mass estimate. Over all $r=0,\ldots,10$ and $f=-1,0,+1$, Lean verifies
$$|m_{\rm cfg}(33,r,f)-16.88|<0.05\ {\rm MeV}\quad\Longleftrightarrow\quad f=-1\ \text{and}\ r\in\{3,7\}.$$
This equivalence holds on the boson branch. On the fermion branch ($\delta_{\rm sector}=0$, $m_F(33)=17.088760$ MeV, [[YMEP.Audit4.f33_mass]]) the $f=-1$ configurations $r\in\{4,10\}$ at $16.833546$ MeV ($z_{\rm combined}=-0.929$) and $r\in\{3,7\}$ at $16.929251$ MeV ($z_{\rm combined}=+0.985$) also lie within $1\sigma$ ([[YMEP.Audit4.f33_half_one_sigma]], [[YMEP.Audit4.f33_fivesixteenths_one_sigma]]; pulls to three decimals: [[YMEP.Audit4.f33_half_z]], [[YMEP.Audit4.f33_fivesixteenths_z]]). Scanning a configuration family is a look-elsewhere situation (Gross–Vitells 2010, ref. 14). The minimal family has $13$ distinct masses per sector branch, so the compatibility of one of them is weaker evidence than a single fixed prediction. This is a configuration-compatibility result for the cited mass estimates. Neither the boundary condition nor the mass comparison selects the physical internal channel or its sector branch, establishes its production rate, or identifies the anomaly as a particle of this model. If the stated configuration is realized and couples to the measured channel, $16.868324$ MeV is its conditional mass target. The full configuration family is displayed because the comparison concerns existing anomalies, rather than an independently observed new state.

> **Formal verification:** [[YMEP.GhostCfg.framed33_combined_one_sigma]], [[YMEP.GhostCfg.framed33_carbon_one_sigma]], [[YMEP.GhostCfg.baseline_outside_combined_one_sigma]], [[YMEP.GhostCfg.minimal_family_one_sigma_iff]].

### 10.4 Conditional inelastic recoil signature

LUX-ZEPLIN reports a nuclear-recoil candidate at $248\pm23_{\rm stat}\pm23_{\rm sys}$ keV (ref. 65). A recoil energy is not a rest-mass measurement. The same discrete configuration structure nevertheless supplies a possible inelastic gap: for $r=4$, $w_r=1/2$, so the $f=0$ and $f=-1$ branches at a common $N$ have
$$\Delta=m_{\rm cfg}(N,4,0)-m_{\rm cfg}(N,4,-1)=\frac{m_0}{2}=0.255213304\ {\rm MeV},$$
provided the longitudinal indices stay positive. The analogous low-energy branch pair is not by itself an explanation of the recoil. Consider instead higher unoccupied sectors with a heavier incoming configuration of mass $m$, a target nucleus of mass $M$, and an allowed exothermic transition. In the nonrelativistic two-body limit with $\Delta\ll m$, the recoil peak satisfies (Dent and Newstead, eq. (2), ref. 66)
$$E_0=\frac{\mu}{M}\Delta,\qquad \mu=\frac{mM}{m+M},\qquad \frac{E_0}{\Delta}=\frac{x}{1+x},\quad x=\frac mM.$$
The dependence is on the dimensionless mass ratio $x$. For $0<x<\infty$ the peak can lie anywhere in $(0,m_0/2)$. The comparison below therefore **assumes** the heavy family $x\ge6$. This restriction is not derived here. It coincides with the smallest integer ratio for which the whole window lies inside the quadrature $1\sigma$ band $[215.47,\,280.53]$ keV. At $x=5$ the lower edge is $5m_0/12=212.68$ keV, outside the band. For a xenon target ($M\approx122$ GeV) the assumption requires $m\gtrsim0.73$ TeV. Under this assumption,
$$\frac67\le\frac{x}{1+x}<1\quad\Longrightarrow\quad \frac{3m_0}{7}\le E_0\le\frac{m_0}{2},$$
with strict upper inequality for finite $x$ (the certificate proves $\le$). This gives $218.754\le E_0<255.214$ keV at the central inputs. The entire interval is within the measured quadrature $1\sigma$ interval, since
$$(E_0-0.248)^2<0.023^2+0.023^2\qquad\text{(energies in MeV)}.$$
The approximation can be checked directly. At zero incoming speed, energy conservation gives the outgoing particle energy $m-E_R$ and the target recoil momentum satisfies $p^2=E_R^2+2ME_R$. Its outgoing on-shell condition is
$$(m-E_R)^2-(E_R^2+2ME_R)=(m-\Delta)^2.$$
Solving yields the exact two-body recoil (PDG Kinematics, eq. (49.16), ref. 70),
$$E_R^{\rm exact}=\frac{\Delta(2m-\Delta)}{2(m+M)},\qquad E_0-E_R^{\rm exact}=\frac{\Delta^2}{2(m+M)}.$$
For $M\ge10$ GeV, $m\ge6M$ and $\Delta=m_0/2$, Lean bounds the correction by $0\le E_0-E_R^{\rm exact}<1$ eV and verifies that the exact zero-speed recoil remains within the same experimental $1\sigma$ interval. This correction is distinct from Doppler broadening induced by an incident kinetic energy distribution.

This is a conditional kinematic prediction for an exothermic transition between topological knot configurations. Its physical realization additionally requires an allowed transition and a sufficiently populated incoming state. The model makes no claim that such particles exist as astrophysical dark matter; the observation simply highlights that if a discrete half-turn topological de-excitation $\Delta = m_0/2$ occurs in quantum two-body nuclear scattering with $x\ge6$, its kinematic recoil window is $218.8$–$255.2$ keV, compatible with the candidate event reported in ref. 65. Because the cut $x\ge6$ is not derived and is the minimal integer cut with this property, this compatibility is a consistency check, not an independent prediction of the recoil energy.

> **Formal verification:** [[YMEP.GhostCfg.half_turn_gap]], [[YMEP.GhostCfg.reduced_mass_recoil]], [[YMEP.GhostCfg.recoil_ratio]], [[YMEP.GhostCfg.heavy_recoil_bounds]], [[YMEP.GhostCfg.heavy_recoil_one_sigma]], [[YMEP.GhostCfg.ratio_five_outside_one_sigma]] (at $x=5$ the peak lies outside the band), [[YMEP.GhostCfg.recoil_from_conservation]], [[YMEP.GhostCfg.recoil_approximation_error]], [[YMEP.GhostCfg.recoil_error_sub_eV]], [[YMEP.GhostCfg.exact_recoil_one_sigma]].

### 10.5 Virtual contributions and pole targets

An unoccupied sector and a virtual contribution describe different mathematical objects. If a configuration couples to an external channel, a possible scalar propagator contribution has the form
$$\mathcal A(s)\ \supset\ \frac{g_{\rm in}g_{\rm out}}{s-m_{\rm cfg}^2+i m_{\rm cfg}\Gamma}.$$
In the zero-width limit, the denominator vanishes at $s=m_{\rm cfg}^2$; for spacelike $s\le0$ and positive mass it cannot vanish (Taylor, §8, ref. 67). The spectrum can therefore supply conditional pole locations, while the residues, widths and existence of the coupling require dynamics. In particular, $16.868324$ MeV is the pole-mass target of the configuration above if that coupling exists. It is not a prediction that every off-shell intermediate contribution is an additional particle.

Measurements such as dynamical-Casimir photon production (ref. 68), and theoretical treatments of rapidly switched detectors sampling vacuum fluctuations (ref. 69), do not provide a measured MeV resonance to identify with these sectors. The present prediction concerns the mass and possible channel-dependent pole of a specified framed configuration, not a claim that virtual-particle observations establish the ghost spectrum.

> **Formal verification:** [[YMEP.GhostCfg.pole_location]], [[YMEP.GhostCfg.spacelike_no_pole]].


---

## 11. Conclusion

Conditional on four input categories — topological structure (realized by the companion mesh), $\alpha$, $G$ and the Yang–Mills heat-kernel charge cost — and the stated physical identifications, the construction gives:

1. the six integers $(3,1,11,10,15,1000)$ as readouts of the mesh (with spatial dimension $d=3$; §3);
2. the mass quantum $m_0=\tfrac{1000}{15}M^*_{\rm Pl}\,\alpha^{11}\,[1+\alpha\cos^2(\pi/10)(1+\alpha(1-11))]=0.51043$ MeV, with $m_\mu^{\rm meas}/m_0\simeq207.0001$ (§4);
3. the model's admissibility spectrum: odd $N$ by the relative holonomy cost of the framed knot, the LOCKED/FREE split by $\Delta_N(e^{2\pi i/10})$, and the order $10$ of the phase by the magnetic-translation argument on the $10$-site cell (§5);
4. the charged single-knot prescription $m(N)=m_0|N+\delta_{\rm slip}(N)|$, the separate additive pair rule, and offsets and crystal parameters expressed through $\alpha$ and the mesh integers (§6);
5. the lepton integers $207$ and $3481$ from a $\mathbb Z_3$-symmetric mass matrix with the prescribed cyclic boundary phase $\varphi=2/9$ rad and $Q=\tfrac23$ from equal sector weighting, the up integer $5$ as the first LOCKED knot, and the remaining eight integers by maximum likelihood (§7);
6. the neutrinos: $m_1=0$, $m_2/m_3=(\sqrt2-1)^2$, $m_3=0.0503$ eV at leading Schur order, conditional on the neutral heavy-block identification and its elimination of the two-dimensional heavy block of the neutral sector with the strand step as its transfer matrix (§7.5); $\Delta m^2_{21}$ at $-0.2\sigma$, $\Delta m^2_{31}$ at $-0.1\sigma$ (fit without Super-Kamiokande atmospheric data) or $+0.9\sigma$ (with them), and $\sum m_\nu=0.059$ eV;
7. antiparticle masses equal to particle masses, and certified ghost masses for the unoccupied odd sectors (§§8, 10).

The 12 assigned spectrum lines agree with the measured ones with $\chi^2=0.017474$ (diagonal covariance), $0.11\le\chi^2_{\rm cov}\le0.16$ (common-mode covariance approximation, Mahalanobis radius $\le0.40$), and arithmetic BIC proxies $[2.959,2.986]\times10^6$ or $[142,144]$ under the $k=0$ or $k=8$ penalty conventions; these are not established joint model evidences; the conditional product of the five narrow-error single-line factors is $3.58\times10^9$ to $3.63\times10^9$; the other seven rows are dense and have factors near unity in the equal-spacing null (§9).

The inputs and structural identifications are collected in Appendix D. The exact seesaw correction is bounded in Lean and leaves both neutrino splittings inside their stated $1\sigma$ ranges. Topology supplies the structural framework; the mesh supplies the realization used in the formal verification.

---

## Use of generative AI

Generative AI was used to compose this manuscript from the author's pre-draft and to assist in writing and verifying the Lean formalization. AI-generated prose is not a proof certificate; the formal claims rest on the Lean development, which was checked by three independent kernels. Lean's own kernel (Lean 4.36.0-rc2; de Moura and Ullrich, ref. 109) compiles the library from source in the guarded build of Appendix A, and the reference checker confirms the types and transitive axioms of all 1194 cited declarations. The library was then exported with lean4export (ref. 112): every declaration of the EP project and of the ported companion files, together with every Lean core and Mathlib declaration they depend on. Two external type checkers that share no code with Lean's C++ kernel re-checked that export. nanoda (Bailey, ref. 110), written in Rust, accepted all 65,906 declarations with only `propext`, `Classical.choice` and `Quot.sound` permitted. con-leche (Lean FRO, ref. 111), a kernel written in Lean with a machine-checked proof that no environment it accepts contains a proof of `False`, accepted all 63,610 declarations in its verified mode, which also declines any non-standard axiom. Both external checkers reject `sorry`, `native_decide`, an added axiom and a tampered proof term. No `sorry` occurs in the development, and it uses only the standard axioms. The manuscript went through four referee audits and a final external-checker audit.

Kernel checking certifies that each Lean proof proves its Lean statement. It does not certify that a Lean statement says exactly what the corresponding sentence of the paper says. Translation between mathematical prose and a formal language can lose or shift meaning, and a machine-checked formalization does not by itself validate the natural-language argument it is meant to capture (Bastounis, Circelli and Hansen, ref. 113). Every effort was made to keep the two aligned: each formal result is cited by its declaration name beside the claim it supports (Appendix A lists all 1194 cited declarations), and the audits compared the cited statements with the text. Errors may remain all the same, introduced by the author or by the AI tools, as in any mathematical paper. Where the text and a cited Lean statement disagree, the Lean statement is what has been verified, and the text will be corrected to match. Corrections will be made in revised versions of this preprint, and reports of discrepancies are welcome. The author takes full responsibility for the content of this work, including any errors that remain.

## References

1. Alexander, J. W. (1928). Topological invariants of knots and links. *Trans. Amer. Math. Soc.* **30**, 275–291.
2. Aubry, S. (1983). The twist map, the extended Frenkel–Kontorova model and the devil's staircase. *Physica D* **7**, 240–257.
3. BESIII Collaboration (2024). Observation of the $X(2370)$ and its spin-parity. arXiv:2312.05324.
4. Braun, O. M., & Kivshar, Y. S. (1998). Nonlinear dynamics of the Frenkel–Kontorova model. *Physics Reports* **306**, 1–108.
5. Brannen, C. A. (2006). The lepton masses (phase $\delta=2/9$ of the Koide parametrisation).
6. Coleman, S. (1975). Quantum sine-Gordon equation as the massive Thirring model. *Phys. Rev. D* **11**, 2088–2097.
7. Coleman, S., & Hill, B. (1985). No more corrections to the topological mass term in QED$_3$. *Phys. Rev. D* **31**, 671–676.
8. Cremmer, E., Julia, B., & Scherk, J. (1978). Supergravity theory in 11 dimensions. *Nucl. Phys. B* **143**, 359–371.
9. D'Agostini, G. (1994). On the use of the covariance matrix to fit correlated data. *Nucl. Instrum. Meth. A* **346**, 306–311.
10. Finkelstein, D., & Rubinstein, J. (1968). Connection between spin, statistics, and kinks. *J. Math. Phys.* **9**, 1762–1779.
11. Freedman, M. H., He, Z.-X., & Wang, Z. (1994). Möbius energy of knots and unknots. *Ann. Math.* **139**, 1–50.
12. Frenkel, J., & Kontorova, T. (1938). On the theory of plastic deformation and twinning. *J. Phys. USSR* **1**, 137–149.
13. Friedel, J. (1952). The distribution of electrons round impurities in monovalent metals. *Phil. Mag.* **43**, 153–189.
14. Gross, E., & Vitells, O. (2010). Trial factors for the look elsewhere effect in high energy physics. *Eur. Phys. J. C* **70**, 525–530.
15. Hamann, & Rizzo. *TFPT — Architecture and the E8 Compiler*, v5.4 rev 8, §6.1, Eq. (27).
16. Hill, R. J., & Plestid, R. (2023). Factorization of QED corrections. arXiv:2309.07343.
17. Hu, B., Li, B., & Zhao, H. (2001). Mode-locking of incommensurate phase by quantum zero-point energy in the Frenkel–Kontorova model. *Europhys. Lett.* **53**, 145. arXiv:cond-mat/0106423.
18. Jaynes, E. T. (1957). Information theory and statistical mechanics. *Phys. Rev.* **106**, 620–630.
19. Johansson, F. (2017). Arb: efficient arbitrary-precision midpoint-radius interval arithmetic. *IEEE Trans. Comput.* **66**, 1281–1292.
20. Kass, R. E., & Raftery, A. E. (1995). Bayes factors. *J. Amer. Statist. Assoc.* **90**, 773–795.
21. Kauffman, L. H. (1993). *Knots and Physics* (World Scientific, Singapore).
22. Koide, Y. (1982). Fermion–boson two-body model of quarks and leptons and Cabibbo mixing. *Lett. Nuovo Cimento* **34**, 201–205.
23. Loss, D. (1992). Parity effects in a Luttinger liquid: diamagnetic and paramagnetic ground states. *Phys. Rev. Lett.* **69**, 343–346.
24. Lüders, G. (1957). Proof of the TCP theorem. *Ann. Phys.* **2**, 1–15.
25. Martí-Sabaté, M., & Torrent, D. (2021). Zak's phase in non-symmetric one-dimensional crystals. arXiv:2107.10144.
26. Nabarro, F. R. N. (1947). Dislocations in a simple cubic lattice. *Proc. Phys. Soc.* **59**, 256–272.
27. Nelson, E. (2026). *Dimensionless Invariants and Convergence on a Close-Packed Hexagonal Mesh*. Zenodo preprint, [doi:10.5281/zenodo.25659781](https://doi.org/10.5281/zenodo.25659781) (v1.0.0: [doi:10.5281/zenodo.25659782](https://doi.org/10.5281/zenodo.25659782); software archive: [doi:10.5281/zenodo.25659631](https://doi.org/10.5281/zenodo.25659631)).
28. Pati, J. C., & Salam, A. (1974). Lepton number as the fourth "color". *Phys. Rev. D* **10**, 275–289.
29. Peierls, R. E. (1940). The size of a dislocation. *Proc. Phys. Soc.* **52**, 34–37.
30. Rivero, A., & Gsponer, A. (2005). The strange formula of Dr. Koide. hep-ph/0505220.
31. Sommerfeld, A. (1931). Über die Beugung und Bremsung der Elektronen. *Ann. Phys.* **403**, 257–330; Gamow, G. (1928). *Z. Phys.* **51**, 204–212; Sakharov, A. D. (1948). *Zh. Eksp. Teor. Fiz.* **18**, 631.
32. Schwinger, J. (1948). On quantum-electrodynamics and the magnetic moment of the electron. *Phys. Rev.* **73**, 416–417.
33. Witten, E. (1989). Quantum field theory and the Jones polynomial. *Comm. Math. Phys.* **121**, 351–399.
34. Wilson, K. G. (1974). Confinement of quarks. *Phys. Rev. D* **10**, 2445–2459.
35. Yang, C. N., & Mills, R. L. (1954). Conservation of isotopic spin and isotopic gauge invariance. *Phys. Rev.* **96**, 191–195.
36. Zak, J. (1964). Magnetic translation group. *Phys. Rev.* **134**, A1602–A1606.
37. Zak, J. (1989). Berry's phase for energy bands in solids. *Phys. Rev. Lett.* **62**, 2747–2750.
38. 't Hooft, G. (1978). On the phase transition towards permanent quark confinement. *Nucl. Phys. B* **138**, 1–25.
39. Reinhardt, H., & Engelhardt, M. (2004). Center vortices in Yang–Mills theory: confinement and topological aspects. *AIP Conf. Proc.* **717**, 359–373.
40. Guttman, L. (1946). Enlargement methods for computing the inverse matrix. *Ann. Math. Statist.* **17**, 336–343; Haynsworth, E. V. (1968). Determination of the inertia of a partitioned Hermitian matrix. *Linear Algebra Appl.* **1**, 73–81.
41. Jin, Song (2011). Partitioning technique for a discrete quantum system. arXiv:1105.6168; Sanz, Solano, Egusquiza (2015). Beyond adiabatic elimination: effective Hamiltonians and singular perturbation. arXiv:1503.01369.
42. OEIS A000129 (Pell numbers); Properties of the Ammann–Beenker tiling and its square approximants, arXiv:2308.07701.
43. Esteban, I., et al. (2024). NuFit-6.0: updated global analysis of three-flavor neutrino oscillations. *JHEP* **12**, 216. [arXiv:2410.05380](https://arxiv.org/abs/2410.05380).
44. DESI Collaboration (2025). *Constraints on Neutrino Physics from DESI DR2 BAO and DR1 Full Shape*. [arXiv:2503.14744](https://arxiv.org/abs/2503.14744).
45. Burau, W. (1935). Über Zopfgruppen und gleichsinnig verdrillte Verkettungen. *Abh. Math. Sem. Univ. Hamburg* **11**, 179–186; Squier, C. C. (1984). The Burau representation is unitary. *Proc. Amer. Math. Soc.* **90**, 199–202; Okamoto, H. (2016). Braid zeta function and some formulae for the torus type. arXiv:1611.08370.
46. Adnan, et al. (2025). On the number of components of twisted torus links. arXiv:2505.01021; Intawong, et al. (2022). Multiple linking number. arXiv:2212.12463; Kindermann, et al. (2017). Lombardi drawings of knots and links. arXiv:1708.09819.
47. Krajewski, et al. (2003). Quantum creep and quantum creep transitions in 1D sine-Gordon chains. arXiv:cond-mat/0305050; Torrielli, A. (2022). LonTI lectures on sine-Gordon and Thirring. arXiv:2211.01186.
48. Berger (2022). The quantum mechanical problem of a particle on a ring with delta well. arXiv:2211.16149; Johnston (2019). Attractive Kronig–Penney band structures and wave functions. arXiv:1905.12084.
49. Arbuzov, et al. (2011). On relativization of the Sommerfeld–Gamow–Sakharov factor. arXiv:1111.4308.
50. Mahaux, C., & Weidenmüller, H. A. (1969). *Shell-Model Approach to Nuclear Reactions* (North-Holland); Brouwer, P. W. (1995). Generalized circular ensemble of scattering matrices for a chaotic cavity with non-ideal leads. *Phys. Rev. B* **51**, 16878. arXiv:cond-mat/9501025; Savin, D. V. (2017). Fluctuations and correlations in scattering on a resonance coupled to a chaotic background. arXiv:1712.07178; Ceci, et al. (2025). Resolving the $\Delta(1232)$ partial width anomaly. arXiv:2505.16880.
51. Robinson, S. P. (2006). Normalization conventions for Newton's constant and the Planck scale in arbitrary spacetime dimension. arXiv:gr-qc/0609060.
52. Chevyrev, et al. (2024). Villain action in lattice gauge theory. arXiv:2404.09928.
53. Lomonaco, et al. (2006). Topological quantum computing and the Jones polynomial. arXiv:quant-ph/0605004.
54. Sumino, Y. (2009). Family gauge symmetry as an origin of Koide's mass formula and charged lepton spectrum. arXiv:0903.3640; Shulga (2026). Charged-lepton Koide geometry from a Green-dressed compact family cycle. arXiv:2605.10245.
55. Yoon (2005). CPT symmetry and the equality of mass and lifetime. arXiv:hep-ph/0503220.
56. Dvorak, M., & Rinke, P. (2018). Dynamical configuration interaction: quantum embedding that combines wave functions and Green's functions. arXiv:1810.12009; Brion, E., Pedersen, L. H., & Mølmer, K. (2006). Adiabatic elimination in a Lambda system. arXiv:quant-ph/0610056.
57. Hardtke (2019). On Buckingham's Π-theorem. arXiv:1912.08744; Kunzinger (2015). Lie transformation groups: an introduction to symmetry group analysis of differential equations. arXiv:1506.07131.
58. Jentschura, U. D., & Nándori, I. (2014). Attempts at a determination of the fine-structure constant from first principles: a brief historical overview. [arXiv:1411.4673](https://arxiv.org/abs/1411.4673); Wyler, A. (1969). *C. R. Acad. Sci. Paris A* **269**, 743.

59. Balasubramanian, V., Fliss, J. R., Leigh, R. G., & Parrikar, O. (2017). Multi-boundary entanglement in Chern–Simons theory and link invariants. *JHEP* **04**, 061. [arXiv:1611.05460](https://arxiv.org/abs/1611.05460), eqs. (9), (16).
60. Alvarez, M., & Labastida, J. M. F. (1993). Analysis of observables in Chern–Simons perturbation theory. *Nucl. Phys. B* **395**, 198–238. [arXiv:hep-th/9110069](https://arxiv.org/abs/hep-th/9110069).
61. Krasznahorkay, A. J., et al. (2022). New anomaly observed in $^{12}$C supports the existence and the vector character of the hypothetical X17 boson. *Phys. Rev. C* **106**, L061601. [arXiv:2209.10795](https://arxiv.org/abs/2209.10795).
62. PADME Collaboration (2025; revised 2026). Search for a new 17 MeV resonance via $e^+e^-$ annihilation with the PADME Experiment. *JHEP* **11**, 007. [arXiv:2505.24797v2](https://arxiv.org/abs/2505.24797v2).
63. Arias-Aragón, F., Grilli di Cortona, G., Nardi, E., & Toni, C. (2026). Combined evidence for the X17 boson after PADME results on resonant production in positron annihilation. [arXiv:2504.11439v2](https://arxiv.org/abs/2504.11439v2).
64. MEG II Collaboration (2024). Search for the X17 particle in $^7\mathrm{Li}(\mathrm p,e^+e^-){}^8\mathrm{Be}$ processes with the MEG II detector. [arXiv:2411.07994](https://arxiv.org/abs/2411.07994).
65. LZ Collaboration (2026). Search for dark matter particle interactions in an extended nuclear recoil energy window with the LUX-ZEPLIN (LZ) experiment. [arXiv:2609.02823](https://arxiv.org/abs/2609.02823).
66. Dent, J. B., & Newstead, J. L. (2026). Exothermic and endothermic inelastic dark matter interpretations at LZ: sideband constraints and future prospects. [arXiv:2609.04673](https://arxiv.org/abs/2609.04673), eqs. (1)–(3).
67. Taylor, T. R. (2017). A course in amplitudes. [arXiv:1703.05670](https://arxiv.org/abs/1703.05670), §8.
68. Wilson, C. M., et al. (2011). Observation of the dynamical Casimir effect in a superconducting circuit. *Nature* **479**, 376–379. [arXiv:1105.4714](https://arxiv.org/abs/1105.4714).
69. Sajeendran, A., & Ralph, T. C. (2026). Time-energy uncertainty relation from subcycle mode vacuum fluctuations of a quantum field. [arXiv:2603.27468v2](https://arxiv.org/abs/2603.27468v2).

70. Particle Data Group (2025). *Kinematics*, §49.4.2, eq. (49.16). [Review of Particle Physics](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-kinematics.pdf).

71. Barrett, J. W., Kerr, S., & Louko, J. (2013). A topological state sum model for fermions on the circle. *J. Phys. A: Math. Theor.* **46**, 185201. [arXiv:1211.4557](https://arxiv.org/abs/1211.4557), Appendix B.
72. Colbois, B., Provenzano, L., & Savo, A. (2022). Isoperimetric inequalities for the magnetic Neumann and Steklov problems with Aharonov–Bohm magnetic potential. *Journal of Geometric Analysis* **32**, 285. [arXiv:2201.11100](https://arxiv.org/abs/2201.11100), Appendix B.4.
73. Hyder, A., & Martinazzi, L. (2025). One-dimensional half-harmonic maps into the circle and their degree. [arXiv:2405.18037v2](https://arxiv.org/abs/2405.18037v2), §2 and Lemma 5.1.
74. Dörfler, F., & Bullo, F. (2013). Kron Reduction of Graphs with Applications to Electrical Networks. *IEEE Transactions on Circuits and Systems I* **60**, 150–163. [arXiv:1102.2950](https://arxiv.org/abs/1102.2950).
75. Bahr, B., Dittrich, B., & Steinhaus, S. (2011). Perfect discretization of reparametrization invariant path integrals. *Physical Review D* **83**, 105026. [arXiv:1101.4775](https://arxiv.org/abs/1101.4775).
76. Chae, D., & Constantin, P. (2015). Remarks on a Liouville-type theorem for Beltrami flows. *Int. Math. Res. Not. IMRN* **2015**(7), 1912–1918; Nadirashvili, N. (2014). Liouville theorem for Beltrami flows. *Geom. Funct. Anal.* **24**, 916–924.
77. Kottos, T., & Smilansky, U. (2003). Quantum graphs: resonances, nodal count and scattering. *J. Phys. A: Math. Gen.* **36**, 3501. [arXiv:nlin/0207049](https://arxiv.org/abs/nlin/0207049); Behrndt, J., Malamud, M. M., & Neidhardt, H. (2017). Scattering matrices and Dirichlet-to-Neumann maps. *J. Funct. Anal.* **273**, 1970–2025. [arXiv:1511.02376](https://arxiv.org/abs/1511.02376).
78. Dashen, R. F., Hasslacher, B., & Neveu, A. (1974). Nonperturbative methods and extended-hadron models in field theory. I. Semiclassical functional methods; II. Two-dimensional models and extended hadrons. *Phys. Rev. D* **10**, 4114–4129, 4130–4138; Rajaraman, R. (1982). *Solitons and Instantons* (North-Holland, Amsterdam).
79. Langreth, D. C. (1966). Friedel sum rule for Anderson's model of localized impurity states. *Phys. Rev.* **150**, 516–518; Calogero, F. (1967). *Variable Phase Approach to Potential Scattering* (Academic Press, New York).
80. Symanzik, K. (1981). Schrödinger representation and Casimir effect in renormalizable quantum field theory. *Nucl. Phys. B* **190**, 1–44; Bordag, M., Hennig, D., & Robaschik, D. (1992). Vacuum energy in quantum field theory with external potentials concentrated on planes. *J. Phys. A: Math. Gen.* **25**, 4483–4498.
81. Rousselle, O. (2026). Effective flavor interaction for the charged-lepton mass hierarchy and the Koide relation. [arXiv:2608.19277](https://arxiv.org/abs/2608.19277); Koovely, S., & Bovet, A. (2024). Evolution of conditional entropy for diffusion dynamics on graphs. [arXiv:2404.14950](https://arxiv.org/abs/2404.14950).

82. NIST Digital Library of Mathematical Functions. §24.8(i), Fourier series, eq. (24.8.1). [Bernoulli-polynomial Fourier identity](https://dlmf.nist.gov/24.8.E1).
83. Schwarz, G. (1978). Estimating the dimension of a model. *Annals of Statistics* **6**, 461–464. [Original paper](https://sites.stat.washington.edu/courses/stat527/s13/readings/ann_stat1978.pdf).
84. NIST/SEMATECH e-Handbook of Statistical Methods. §1.3.6.6.6, [Chi-square distribution](https://www.itl.nist.gov/div898/handbook/eda/section3/eda3666.htm).
85. Hurvich, C. M., & Tsai, C.-L. (1989). Regression and time series model selection in small samples. *Biometrika* **76**, 297–307.
86. Bergou, M., Wardetzky, M., Robinson, S., Audoly, B., & Grinspun, E. (2008). Discrete elastic rods. *ACM Transactions on Graphics* **27**, article 63. [Author manuscript](https://www.cs.columbia.edu/cg/pdfs/143-rods.pdf).
87. Kook, W. (2011). Combinatorial Green's function of a graph and applications to networks. *Advances in Applied Mathematics* **46**, 417–423. [Author manuscript](https://www.math.ucdavis.edu/~saito/data/acha.read.s11/kook-combi-greensf.pdf), Theorem 6, Example 2.
88. Süli, E. (2025). Lecture notes on finite element methods for partial differential equations. University of Oxford, §2. [Lecture notes](https://people.maths.ox.ac.uk/suli/fem.pdf).
89. Bridle, S. L., Crittenden, R., Melchiorri, A., Hobson, M. P., Kneissl, R., & Lasenby, A. N. (2002). Analytic marginalization over CMB calibration and beam uncertainty. *Monthly Notices of the Royal Astronomical Society* **335**, 1193–1200. [arXiv:astro-ph/0112114](https://arxiv.org/abs/astro-ph/0112114).
90. MacKay, D. J. C. (2003). *Information Theory, Inference, and Learning Algorithms*. Cambridge University Press, Chapter 28: Model comparison and Occam's razor. [Author's chapter](https://www.inference.org.uk/mackay/itprnn/ps/343.355.pdf).
91. Mussardo, G., Riva, V., & Sotkov, G. (2005). Semiclassical energy levels of sine-Gordon model on a strip with Dirichlet boundary conditions. *Nuclear Physics B* **705**, 548–562. [arXiv:hep-th/0406246](https://arxiv.org/abs/hep-th/0406246), §3.
92. Monaco, R., Mygind, J., & Koshelets, V. P. (2012). Long Josephson tunnel junctions with doubly connected electrodes. *Physical Review B* **85**, 094514. [doi:10.1103/PhysRevB.85.094514](https://doi.org/10.1103/PhysRevB.85.094514).
93. Lührmann, J., & Schlag, W. (2023). Asymptotic stability of the sine-Gordon kink under odd perturbations. [arXiv:2106.09605v2](https://arxiv.org/abs/2106.09605v2), §§3.1–3.2.
94. Miri, M.-A., Heinrich, M., El-Ganainy, R., & Christodoulides, D. N. (2013). Supersymmetric optical structures. *Physical Review Letters* **110**, 233902. [arXiv:1304.6646](https://arxiv.org/abs/1304.6646).
95. Blanco-Pillado, J. J., García Martín-Caro, A., Jiménez-Aguilar, D., & Queiruga, J. M. (2025). Effective actions for domain wall dynamics. *Physical Review D* **111**, 056007. [arXiv:2411.13521v2](https://arxiv.org/abs/2411.13521v2).
96. Herrmann, M., Herzog, R., Schmidt, S., Vidal-Núñez, J., & Wachsmuth, G. (2018). Discrete total variation with finite elements and applications to imaging. [arXiv:1804.07477](https://arxiv.org/abs/1804.07477).
97. Nitta, M. (2015). Fractional instantons and bions in the $O(N)$ model with twisted boundary conditions. *Journal of High Energy Physics* **2015**, 108. [arXiv:1412.7681](https://arxiv.org/abs/1412.7681), §IV.2.
98. Capovilla, R., & Guven, J. (2005). Helfrich–Canham bending energy as a constrained non-linear sigma model. *Journal of Physics A* **38**, 2593–2597. [arXiv:cond-mat/0505429](https://arxiv.org/abs/cond-mat/0505429).
99. Speight, J. M., & Ward, R. S. (1994). Kink dynamics in a novel discrete sine-Gordon system. *Nonlinearity* **7**, 475–484. [arXiv:patt-sol/9911008](https://arxiv.org/abs/patt-sol/9911008), equations (4)–(12).
100. Mitchell, K. A. (2001). Gauge fields and extrapotentials in constrained quantum systems. *Physical Review A* **63**, 042112. [arXiv:quant-ph/0001059](https://arxiv.org/abs/quant-ph/0001059), §II.
101. Schuster, P. C., & Jaffe, R. L. (2003). Quantum mechanics on manifolds embedded in Euclidean space. *Annals of Physics* **307**, 132–143. [arXiv:hep-th/0302216](https://arxiv.org/abs/hep-th/0302216), equations (21)–(30).
102. Estep, D. (1995). A posteriori error bounds and global error control for approximation of ordinary differential equations. *SIAM Journal on Numerical Analysis* **32**, 1–48. [doi:10.1137/0732001](https://doi.org/10.1137/0732001).
103. Nitta, M. (2012). Josephson vortices and the Atiyah–Manton construction. *Physical Review D* **86**, 125004. [arXiv:1207.6958v2](https://arxiv.org/abs/1207.6958v2), §III.2.
104. Eto, M. (2015). J-kink domain walls and the DBI action. *JHEP* **06**, 160. [arXiv:1504.00753](https://arxiv.org/abs/1504.00753), equations (2.1), (2.26)–(2.30), (4.1).
105. Schmidt, T. (2020). *Calculus of Variations*. University of Hamburg, lecture notes, version 9 March 2020, §2.1. [Author notes](https://www.math.uni-hamburg.de/home/comi/CalcVar_Schmidt.pdf).
106. Garibaldi, E., Petite, S., & Thieullen, P. (2017). Calibrated configurations for Frenkel–Kontorova type models in almost periodic environments. *Annales Henri Poincaré*. [doi:10.1007/s00023-017-0589-7](https://doi.org/10.1007/s00023-017-0589-7), introduction.
107. Makeenko, Y. (2009). A brief introduction to Wilson loops and large N. [arXiv:0906.4487](https://arxiv.org/abs/0906.4487), equations (36)–(39).
108. Connors, J. (2016). Math 5520, Lecture 26: numerical integration and Strang consistency. University of Connecticut, 1 April. [Lecture notes](https://www2.math.uconn.edu/~connors/math5520s16/lecture26.pdf).
109. de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. In *Automated Deduction – CADE 28*, Lecture Notes in Computer Science **12699**, 625–635. [Springer, doi link](https://doi.org/10.1007/978-3-030-79876-5_37).
110. Bailey, C. (2026). `nanoda_lib`: an external type checker for the Lean 4 theorem prover, version 0.4.32. [GitHub repository](https://github.com/ammkrn/nanoda_lib).
111. Lean FRO (2026). con-leche: an implementation of the Lean kernel in Lean, with a machine-checked proof that every accepted environment has a set-theoretic model. Distributed with Lean 4.36.0-rc2. [GitHub repository](https://github.com/leanprover/con-leche).
112. The Lean developers (2026). lean4export: a declaration exporter for Lean 4 (NDJSON export format 3.1.0). [GitHub repository](https://github.com/leanprover/lean4export).
113. Bastounis, A., Circelli, F., & Hansen, A. C. (2026). Navier–Stokes lost in translation: Why Lean verification of AI autoformalisation does not guarantee correct natural language proofs. arXiv:2610.08144 [math.AP].

---


## Appendix A: Computational reproducibility

Formal references of the form `[[YMEP.Nu.seesaw_relative_error]]` identify exact declarations in the accompanying Lean project. A `mesh:` prefix identifies the companion mesh artifact; a `file:` prefix identifies an EP source file. These identifiers supplement the mathematical derivations and allow inspection of the hypotheses. The EP reference checker inspects theorem types and transitive axioms; its mesh-reference check verifies source presence and absence of `sorry`, rather than rebuilding the companion project. The mesh companion describes its own full verification audit.

From the archive root, launch verification using `bash lean/run_safe.sh bash ../checker/verify.sh` (or `cd lean && lake exe cache get && lake build YMEP CompanionMesh` followed by `python3 tools/check_lean_refs.py Draft.md`). The guarded launcher builds the library and runs `tools/check_lean_refs.py` under a 13-GiB aggregate memory cap, no swap, and single-thread Lean settings. The standard logical axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. Two external kernels, nanoda and con-leche (refs. 110–111), independently re-check the whole library, with its Lean core and Mathlib dependencies, from a lean4export export (ref. 112). `checker/run_checkers.sh` reproduces that check. A successful check establishes formal validity of the encoded statement, not experimental validation of its physical interpretation.

**Programs.** The numerical results are produced by the compiled programs `particles.c` and `particles_scan.c` and by Python scripts for the figures and the tables. Every printed number of Table 3 is also certified in Lean, independently of the programs.

**Ball arithmetic.** The certified values use midpoint–radius ("ball") arithmetic over $\mathbb Q$ (Arb, Johansson 2017): each operation $+,-,\times,\div,\sqrt{\ },\sin,\arctan$ has an enclosure under its domain hypotheses (in particular a divisor ball must exclude zero); functions enter through a Lipschitz bound and a Taylor remainder. The enclosure of $\sin x$ reduces $x$ by quarter turns and applies the Taylor remainder bound of `Complex.exp_bound`; the enclosure of $\arctan x$ for $0\le x<1$ uses the alternating series, with the reduction $\arctan x=\pi/2-\arctan(1/x)$ for larger $x$. Elementary dimensionless inputs have their individual certified ball radii; there is no universal $10^{-19}$ radius for all derived quantities. The enclosures are built from the certified bounds of $\pi$ and from $\cos^2(\pi/10)=(5+\sqrt5)/8$.

> **Formal verification:** [[file:YMEP/BallArith.lean]], [[YMEP.Trig.sin_enc]], [[YMEP.Trig.arctan_enc]], [[file:YMEP/SlipNumerics.lean]], [[file:YMEP/BallRows.lean]], [[file:YMEP/MarginRows.lean]].

**The scan programs.** The program arrays follow the order $(e,\mu,\tau,u,d,s,c,b,t,W,Z,H)$ (12 rows); sorting the arrays by measured mass is a permutation and the sorted masses are monotone. The `CHECK` of the programs is $|{\rm ours}-{\rm target}|/{\rm tol}\le1\iff|{\rm ours}-{\rm target}|\le{\rm tol}$. The program's `alexander_abs` function is the normalized numerator $|\mathrm{amp}_N|=\sqrt{(1+\cos\theta N)/2}=|\cos(\theta N/2)|$. For $t=e^{i\theta}\ne-1$, the actual Alexander modulus is $|\Delta_N(t)|=|\mathrm{amp}_N|/|\cos(\theta/2)|$. They have the same zero set; an even $N$ is classified unstable, an odd $N$ is LOCKED when this quantity vanishes. The charm breather has $N_{\rm total}=2\cdot1247=2494$. The tension $\xi$ of the programs equals the mode-0 form of §6.3.

> **Formal verification:** [[file:YMEP/ScanCPort.lean]], [[YMEP.ScanC.sorted_perm_12]], [[YMEP.ScanC.sorted_mass_monotone_12]], [[YMEP.ScanC.alexander_abs_eq]], [[YMEP.ScanC.alexander_abs_zero_iff]], [[YMEP.ScanC.charm_Ntotal]], [[YMEP.ScanC.top2_ordered]], [[YMEP.ScanC.top2_fst_le]].

**Random numbers.** The bootstrap uses a 64-bit generator with seed $88172645463325294$; the first three outputs are $1897350369019702155$, $7663827195780117903$, $14249600717436701858$ (equal to the output of the compiled program). The uniform deviate is formed from the upper $53$ bits, $\text{next}\gg11<2^{53}$, and the regularised incomplete gamma function $Q(a,x)=1$ for $x\le0$.

> **Formal verification:** [[file:YMEP/RngChi2.lean]], [[YMEP.Rng.seed_value]], [[YMEP.Rng.step_zero]], [[YMEP.Rng.rng_out_1]], [[YMEP.Rng.rng_out_2]], [[YMEP.Rng.rng_out_3]], [[YMEP.Rng.state_1]], [[YMEP.Rng.state_2]], [[YMEP.Rng.uniform_numerator_lt]].

**Inputs.** Measured masses are exact rationals in [[file:YMEP/PDGInputs.lean]] (electron $0.51099895000(15)$ MeV; muon $105.6583745(24)$ MeV, the CODATA 2014 value as tabulated by the PDG through 2020; tau $1776.93(9)$ MeV, incorporating Belle II 2023; $u$, $d$, $s$, $c$, $b$, $W$, $Z$ as in the PDG 2024 tables; top $172.57\pm0.29$ GeV, the PDG 2024 direct average; Higgs $125.11\pm0.11$ GeV, the ATLAS Run-2 value; CODATA 2018 for $\alpha$, $G$, $\hbar$, $c$). The [2025 PDG summary tables](https://pdg.lbl.gov/2025/tables/contents_tables.html) agree with these for the electron, tau, $u$, $d$, $s$, $c$, $b$, $W$, $Z$ and differ for the muon, top and Higgs (§9.7). The non-script data files of the project are checked in [[file:YMEP/ContextData.lean]]: the separate historical residual dataset has $\sum z^2\in(0.017473,0.017475)$, all $|z|<0.1$; this is not the sum of the rounded pulls printed in Table 3; the integers $3+1+7=11$, $4\cdot5/2=10$, $5\cdot6/2=15$, $10^3=1000$; the charm integer $1247+1247$ is even.

> **Formal verification:** [[YMEP.ContextData.hopf_integers]], [[YMEP.ContextData.residuals_chi2]], [[YMEP.ContextData.residuals_small]], [[YMEP.ContextData.m0_txt_vs_script]], [[YMEP.ContextData.charm_even]], [[YMEP.ContextData.spectrum_counts]], [[YMEP.ContextData.txt_vs_c_port_chi2]], [[YMEP.Inputs.mPlStarOf_default]], [[YMEP.Inputs.m0Of_default_bounds]].

**Figures and build.** The residual figure and the document build use the scripts whose constants and sizes are checked in [[file:YMEP/FigureData.lean]] and [[file:YMEP/BuildPipeline.lean]]: the Friedel wavenumber and strain constants of the figure scripts equal those of §6, the hard-coded $\alpha$ agrees with the input, and the plotting counts (odd range, stem count, labels) are checked.

> **Formal verification:** [[YMEP.Figures.nu_eq]], [[YMEP.Figures.kF_eq]], [[YMEP.Figures.alpha_hardcoded_close]], [[YMEP.Figures.C_hardcoded_vs_xi]], [[YMEP.Figures.Alex_py_eq_c]], [[YMEP.Figures.curvature_ratio]], [[YMEP.Figures.oddRange_card]], [[YMEP.Figures.stem_card]], [[YMEP.Figures.labels_card]], [[YMEP.Build.luaTable_length]], [[YMEP.Build.fixCloser_length]], [[YMEP.Build.splitAbstract_body_length]], [[YMEP.Build.styles_card]].

---

## Appendix B: Derivation chain

$$\boxed{\text{strand mesh}\;\longrightarrow\;(d,\mathrm{Lk},D,N_c,\dim\mathrm{SO}(6),N_c^d)=(3,1,11,10,15,1000)}$$

$$\boxed{G,\hbar,c\;\longrightarrow\;M_{\rm Pl}=\sqrt{\hbar c/G}\;\longrightarrow\;M^*_{\rm Pl}=M_{\rm Pl}/\sqrt{8\pi}}$$

$$\boxed{\alpha,\ N_c\;\longrightarrow\;\xi,\ \varphi_{\rm Zak},\ \delta_{PN},\ \sigma_{e,\rm th};\qquad k=N_c\;\longrightarrow\;\varphi_{\rm geom};\qquad \alpha,\ N_c,\ N_\mu=207\;\longrightarrow\;R^*,\ A_F}$$

$$\boxed{\text{heat-kernel cost},\ M^*_{\rm Pl},\ \alpha,\ \text{mesh integers}\;\longrightarrow\;m_0=0.51043\ \text{MeV}}$$

$$\boxed{m_0,\ \alpha,\ \text{topology}\;\longrightarrow\;m(N)=m_0|N+\delta_{\rm slip}(N)|\ \text{on the charged single-knot branch}}$$

$$\boxed{m(N)\;\longrightarrow\;\text{integers of the 12 particles}\;\longrightarrow\;z\text{-scores}}$$

Particle masses enter only at the last step (selection of eight integers). The charged-lepton integers are obtained from the $\mathbb{Z}_3$-symmetric circulant structure with its prescribed cyclic boundary phase $\varphi=2/9$ (§7.1); the muon ratio of §4.6 is a separate comparison with measurement.

The chain, with a Lean statement for each step: mesh integers [[YMEP.MeshInt.mesh_tuple_eq_m0_integers]]; Planck mass [[YMEP.PlanckConv.reduced_planck_eq]]; per-plaquette ratio and area law [[YMEP.HeatKernel.alphaD_area_law]]; prefactor [[YMEP.PlanckConv.m0_derived]]; radiative factor [[YMEP.Radiative.f_rad_is_bracket]]; numerical value [[YMEP.M0Num.m0_bounds_constants]]; stability [[YMEP.StabPhase.burauCost_zero_iff]]; phase order [[YMEP.StabPhase.holonomy_fixes_order]]; LOCKED/FREE [[YMEP.AlexanderStab.stabZ_locked_iff]]; offsets [[YMEP.StrandEq.deltaSlipV]]; leptons [[YMEP.Circ.circ_tau]]; identification [[YMEP.MLine.gaussLik_le_iff]]; statistics [[YMEP.Stats14.sherman_morrison_chi2]].

---

## Appendix C: Units and tables

**Units.** (Buckingham's $\Pi$ theorem, scaling-group form: Hardtke 2019; Kunzinger 2015.) Every quantity compared with data is dimensionless or a ratio to $m_0$, so the results are independent of the unit system. A common rescaling $\lambda$ of masses leaves $m/m_0$ unchanged; $\mathrm{strandMass}(\lambda m_0,N,\delta)=\lambda\,\mathrm{strandMass}(m_0,N,\delta)$; every monomial $(\lambda m)^a(\lambda m_0)^{-a}$ is invariant; and the dimension of $m/m_0$ is $0$. The polygon ratio $P_n(r)/(2r)$ of a regular $n$-gon inscribed in a circle of radius $r$ is scale invariant and tends to $\pi$ for every $r>0$.

> **Formal verification:** [[YMEP.Units.ratio_scale_invariant]], [[YMEP.Units.strandMass_homogeneous]], [[YMEP.Units.strandMass_div_m0_scale]], [[YMEP.Units.monomial_invariant]], [[YMEP.Units.dim_ratio_mass]], [[YMEP.Units.polygon_ratio_eq]], [[YMEP.Units.polygon_ratio_scale_invariant]], [[YMEP.Units.polygon_ratio_tendsto]].

**Table 2 (stability).** Stability of $N<600$ follows the rule of §5.2 for every $N$ ([[YMEP.V2Checks.table2_classes]], [[YMEP.V2Checks.table2_all]]); the stability column of Table 3 is the rule applied to the $N$ column ([[YMEP.V2Checks.table3_N_stab]]).

**Table 1 (integers).** [[YMEP.V2Checks.table1_integers]], [[YMEP.V2Checks.table1_mesh_route]].

For the self-conjugate Z and Higgs, the signed configurations are identified with a single physical state; the mass identity alone does not establish this state identification.

**Table 4 (antiparticles).** $m_{\bar p}=m_0|{-N}-\delta|=m_p$, certified row by row: [[YMEP.V2Checks.t4_rule]].

**Table C1.** Central-input computational enclosure: $m_0=0.510426609\pm10^{-8}$ MeV for the script conversion ([[YMEP.V2Checks.m0S_tight]]).

---

## Appendix D: Inputs, identifications and verification scope

The formal results certify the consequences of the stated definitions and hypotheses. Physical identifications, truncations and data-dependent assignments remain part of the model specification. The following table records the inputs, identifications and comparison conventions.

| ID | Item | State |
|---|---|---|
| T1 | $\alpha$ | Input 2, stated as an input; no derivation is required. A distinct combinatorial candidate is available: the Wyler-form readout of the mesh is $y\in[137.0360824481643,\,137.0360824481644]$ ([[mesh:EPAlphaIdentification.exact_gap_bounds]]), from $y^4=(8/9)^4\cdot1920\cdot\pi^{D}$, $D=11$, $y\in(137.036082,137.036083)$ ([[YMEP.AlphaStructure.wyler_bounds]]); the factor $1920=2^4\cdot5!$ (Wyler 1969; surveys of first-principles determinations of $\alpha$: Jentschura et al. 2014). |
| T2 | Bond strain $\varepsilon=\sqrt\alpha$ (§6.3) | Follows from the input $\alpha$: $\varepsilon$ is the strain whose energy ratio is $\alpha$ ([[YMEP.CrystalDer.strain_of_energy_ratio]]). |
| S1 | Table 5 rows | Twelve Table 3 rows; benchmarks $k=0,1,8$ against the formal saturated penalty $k_{\rm null}=12$. The diagonal discrepancy is evaluated with the script conversion and leading-integer response. These are proxies; ΔAICc against the saturated null is undefined. |
| D1 | Tau input | $1776.93\pm0.09$ MeV; the comparison value encoded in the certified rows. |
| D2 | Glueball | A composite, excluded from the twelve elementary-particle rows; glueball candidates such as the BESIII $X(2370)$ (ref. 3) are therefore not compared. |
| N1 | Neutral sector (Postulate 5) | The heavy block of the neutral sector is $\kappa P$ with $P$ the strand-tiling transfer matrix; the couplings are isometric with $c=(\alpha/2\pi)m_0$; $\kappa=d\,D\,m_0(1+\delta_e)$. The consequences are certified in §7.5. |

**Structural identifications.** The four inputs are categories of physical input, not four scalar constants sufficient without postulates. The framework also specifies the product weight on $D$ coordinates, the generator normalization, the determinant correction, unit channel widths, the phase-slip prescription, and the equal singlet/doublet entropy weighting. Maximum binary entropy gives $Q=2/3$ under the chosen two-sector weighting, and the separately specified normalized Green-function-drop-to-angle identification fixes $\varphi=2/9$ (§7.1), conditional on its normalization; no dynamical alignment theorem is claimed. The circulant certificates prove the integer rounding conditional on this phase. The match of a parameter-space dimension to a channel strength requires the unit-width prescription. The mesh companion itself permits different centre orders and continuous scattering strengths on the same geometry. These choices are stated so that the physical hypotheses of the formal implications are explicit.

The framed-ribbon self-linking integer and the exponent of a two-strand braid are identified in this model; their equality is not a theorem about arbitrary embeddings. Odd braid exponent guarantees one component in this family. The relative-holonomy cost supplies the model's stability criterion, rather than a general theorem about decay lifetimes or relativistic spin statistics. The Pell recurrence supplies a combinatorial motivation for the neutral heavy-block choice, not a derivation of that physical block or its couplings. The order-ten result additionally assumes the ten-site translation representation and a nondegenerate LOCKED/FREE classification.

**Consistency of $\alpha$.** The closure equation of the cited TFPT paper has its unique positive root at $1/\alpha\in(137.03599915,137.03599925)$, within $1.7\times10^{-7}$ of the input (Appendix E); the quoted interval is close to, but does not contain, the reciprocal input $137.035999084$. It therefore does not identify the input exactly with the root.

**Normalization identities.** The constants in the numerical implementation satisfy the following identities: $\tfrac34$ is the spin-$\tfrac12$ Casimir $j(j+1)$ and $\sqrt{3/4}$ the spin magnitude in units of $\hbar$; $\varphi_{\rm geom}^{\rm boson}=-(N_c-1)/(N_c+2)$ equals $-j(j+1)|_{j=1/2}$ exactly when $N_c=10$, an algebraic characterization of $N_c=10$ conditional on equating those expressions, rather than an independent physical determination. The conformal-algebra readout (§3.1) and crossing-vertex count (§6.2) provide the other stated readings. The value $D=11$ is read from the mesh (§3.1) and equals $3+1+7$; $207$ is obtained from the $\mathbb Z_3$-symmetric structure and prescribed cyclic boundary phase $\varphi=2/9$ in §7.1 and checked against the measured ratio in §4.6.

> **Formal verification:** [[file:YMEP/HandTypedAudit.lean]], [[YMEP.Audit.casimir_half]], [[YMEP.Audit.sqrt_casimir_half]], [[YMEP.Audit.AF_spin_magnitude]], [[YMEP.Audit.phiBoson_eq_neg_casimir_iff]], [[YMEP.Audit.D_candidates]], [[YMEP.Audit.numerology_207]], [[YMEP.Audit.friedel_degeneracy_half]], [[YMEP.Audit.prefactor_two_readings]].

---

## Appendix E: Auxiliary results

These results are proved in the project and used as checks or as structure; they are not links of the chain.

**E.1 Closure equation of Topological Fixed-Point Theory.** The positive root of $F(\alpha)=\alpha^3-2c_3^3\alpha^2-8b_1c_3^6\ln(1/\varphi_{\rm seam}(\alpha))$ with $c_3=1/(8\pi)$, $\varphi_{\rm base}=1/(6\pi)$, $\delta_{\rm top}=3/(256\pi^4)$, $q(\alpha)=\delta_{\rm top}e^{-2\alpha}$, $\varphi_{\rm seam}=\varphi_{\rm base}+q(1-q)^{-5/4}$, $b_1=41/10$ (Hamann–Rizzo, Eq. (27)) exists, is unique, and satisfies $1/\alpha\in(137.03599915,137.03599925)$, so $|1/\alpha-137.035999084|<1.7\times10^{-7}$ (relative $1.3\times10^{-9}$).

> **Formal verification:** [[YMEP.TFPT.F_zero_of_G_zero]], [[YMEP.TFPT.G_lo_neg]], [[YMEP.TFPT.G_hi_pos]], [[YMEP.TFPT.exists_root]], [[YMEP.TFPT.root_close_to_input]], [[YMEP.TFPT.F_neg_small]], [[YMEP.TFPT.F_deriv_pos]], [[YMEP.TFPT.F_strictMonoOn]], [[YMEP.TFPT.F_root_unique]], [[YMEP.TFPT.F_root_exists_unique]].

**E.2 Integers of the closure for the specified E8 data.** For the $E_8$ root system with Coxeter number $h=30$, its exponents coincide with the integers in $[1,30)$ coprime to $30$, rank $=\varphi(30)=8$, $2\sum m_i=240$ is the root count, $\dim=\sum(2m_i+1)=248$. The Coxeter number alone does not determine a root system or this exponent list. With these specified $E_8$ data, the constants are $c_3=1/(\mathrm{rank}\cdot\pi)$, $\varphi_{\rm base}=\tfrac43c_3$, $\delta_{\rm top}=48c_3^4$, and $b_1=\tfrac43\cdot3+\tfrac1{10}\cdot1=41/10$, $M=10b_1=41$.

> **Formal verification:** [[YMEP.E8.exponents_eq]], [[YMEP.E8.rank_eq_totient]], [[YMEP.E8.sum_exponents]], [[YMEP.E8.roots_eq]], [[YMEP.E8.dim_eq]], [[YMEP.E8.c3_eq]], [[YMEP.E8.phiBase_eq]], [[YMEP.E8.dtop_eq]], [[YMEP.E8.b1_eq]], [[YMEP.E8.M_eq]].

**E.3 Möbius energy.** The Möbius energy $E(\gamma)=\iint(1/|x-y|^2-1/d(x,y)^2)\,dx\,dy$ of the round circle is $4$: with the arc distance $u\in(0,\pi]$ and $|x-y|=2\sin(u/2)$, the truncated energy is $E_\varepsilon=4\pi\int_\varepsilon^\pi k(\theta)\,d\theta$, $k(\theta)=1/(4\sin^2(\theta/2))-1/\theta^2$, $\int_\varepsilon^\pi k=1/\pi-F(\varepsilon)$ with $F(\theta)=1/\theta-\tfrac12\cot(\theta/2)$, $0\le F(\varepsilon)\le\varepsilon/6$; thus $E_\varepsilon\to4$. The minimality of $4$ and the threshold $4+6\pi$ for unknotting are those of Freedman–He–Wang. The gap $6\pi$ gives $\varphi_{\rm base}=1/(6\pi)$.

> **Formal verification:** [[YMEP.Mobius.hasDerivAt_F]], [[YMEP.Mobius.integral_k]], [[YMEP.Mobius.F_bounds]], [[YMEP.Mobius.truncated_energy]], [[YMEP.Mobius.truncated_energy_tendsto]], [[YMEP.Mobius.unordered_half]], [[YMEP.Mobius.phiBase_eq_inv_gap]].

**E.4 Knot energy and normal modes.** The discrete Möbius term $1/r^2-1/a^2\ge0$ for $0<r\le a$; a chord is at most the arc; the string normal-mode frequencies satisfy $\omega_n/\omega_1=n$ and the bending modes $(\omega_n/\omega_2)^2=n^2(n^2-1)/12$; for the range of modes used $9^2(9^2-1)/12<24^2$ and $8<207$.

> **Formal verification:** [[YMEP.KnotEnergy.mobius_term_nonneg]], [[YMEP.KnotEnergy.chord_le_arc]], [[YMEP.KnotEnergy.string_ratio]], [[YMEP.KnotEnergy.bending_ratio_sq]], [[YMEP.KnotEnergy.script_range_max_bending]], [[YMEP.KnotEnergy.script_range_max_string]].

**E.5 Lattice loops and torus knots.** The scripts approximate writhe/linking by a midpoint Gauss sum, whose algebraic kernel is symmetric under exchanging segments and odd under reversing one tangent. Their twist routine is set to zero, so their computed $N$ equals their computed writhe; this is a script convention, not a proof that arbitrary framed knots have zero twist or that midpoint quadrature equals the continuum Gauss integral; the numbers of non-adjacent edge pairs of lattice loops of $3,4,5,6,7,8,10$ edges are certified; the direction set is closed under negation; the radial vector is a unit vector, and the torus-knot parametrisation is periodic; the numbers of coprime pairs $(p,q)$ used for $T(p,q)$ are certified.

> **Formal verification:** [[YMEP.Loops.gaussTerm_swap]], [[YMEP.Loops.gaussTerm_neg_left]], [[YMEP.Loops.segGauss_swap]], [[YMEP.Loops.computeTwist_zero]], [[YMEP.Loops.N_eq_writhe]], [[YMEP.Loops.edgePairs_card_3]], [[YMEP.Loops.edgePairs_card_4]], [[YMEP.Loops.edgePairs_card_5]], [[YMEP.Loops.edgePairs_card_6]], [[YMEP.Loops.edgePairs_card_7]], [[YMEP.Loops.edgePairs_card_8]], [[YMEP.Loops.edgePairs_card_10]], [[YMEP.Loops.dirs_closed_under_neg]], [[YMEP.Loops.dirs_length]], [[YMEP.Loops.radial_dot_self]], [[YMEP.Loops.push_sub_gamma]], [[YMEP.Loops.push_dist_sq]], [[YMEP.Loops.gamma_periodic]], [[YMEP.Loops.coprimePairs_card_5_5]], [[YMEP.Loops.coprimePairs_card_12_12]].

**E.6 Braids.** In the scripts' $B_3$ word convention, the operation named `mirror` reverses the word and inverts each letter, hence evaluates to the group inverse (`eval_mirror`). A geometric braid mirror inverts each generator without reversing order; the two operations agree on the one-generator two-strand family used for masses, not on general $B_3$ words; the full twist is $\Delta^2=(\sigma_1\sigma_2)^3$, central, and both full-twist words used equal it; concatenation of words does not commute as tuples; $\mathrm{cpt}_3=\mathrm{reverse}\circ\mathrm{swap}$, $\mathrm{cpt}_4=\mathrm{swap}$; the number of valid first-generation braids is $4$, and the electron braid is not in the CPT set.

> **Formal verification:** [[YMEP.Braid.braid_relation]], [[YMEP.Braid.mirror_mirror]], [[YMEP.Braid.evalLetter_inv]], [[YMEP.Braid.eval_mirror]], [[YMEP.Braid.fullTwist_versions_agree]], [[YMEP.Braid.word_concat_not_commute]], [[YMEP.Braid.cpt3_eq]], [[YMEP.Braid.cpt4_eq]], [[YMEP.Braid.cpt4_invariant_iff]], [[YMEP.Braid.valid_first_gen_braids_count]], [[YMEP.Braid.electron_braid_not_in_cpt_set]].

**E.7 Ribbon twists, charge and colour.** The eight first-generation states have twist triples $(t_1,t_2,t_3)$ with $\sum t=3q$ ($q$ the electric charge), so $q=\sum t/3$; the $D_2$ coordinates satisfy $y-x=\chi$ for all integers $F,\chi$; the electron and the up quark have the same $D_2$ coordinates; the proton has colour $(1,1,1)$ and is colourless; $6$ of the $27$ colour choices are colourless; the numerators of the twist-difference operators $\lambda_3,\lambda_8$ on the up-type states are computed, and these operators are not pointwise the Gell-Mann matrices.

> **Formal verification:** [[YMEP.Helon.sum_twists]], [[YMEP.Helon.charge_eq_q]], [[YMEP.Helon.twists_e]], [[YMEP.Helon.twists_nu]], [[YMEP.Helon.twists_uR]], [[YMEP.Helon.twists_uG]], [[YMEP.Helon.twists_uB]], [[YMEP.Helon.twists_dR]], [[YMEP.Helon.twists_dG]], [[YMEP.Helon.twists_dB]], [[YMEP.Helon.charge_u]], [[YMEP.Helon.charge_d]], [[YMEP.Helon.charge_e]], [[YMEP.Helon.d2_coords_left]], [[YMEP.Helon.d2_y_sub_x]], [[YMEP.Helon.e_and_u_same_d2]], [[YMEP.Helon.proton_colorless]], [[YMEP.Helon.colorless_assignments]], [[YMEP.Helon.proton_charge]], [[YMEP.Helon.lambda3_up]], [[YMEP.Helon.lambda3_not_pointwise_gellmann]], [[YMEP.Helon.lambda8_up]], [[YMEP.Helon.lambda8_not_fundamental]].

**E.8 Fritzsch mass matrix.** The matrix has $\det=-m_1m_2m_3$, $\mathrm{tr}=A$, vanishing entries $(1,1)$, $(2,2)$, $(1,3)$ and non-vanishing $(3,3)=m_3$; for $0<m_1<m_2<m_3$ no choice of signs $s_i$ gives $\sum s_im_i=m_3$ (no exact eigenvalues from the diagonal); and $m=yv/\sqrt2$ round-trips: $(\sqrt2\,m/v)\,v/\sqrt2=m$.

> **Formal verification:** [[YMEP.Yukawa.det_fritzsch]], [[YMEP.Yukawa.det_fritzschMass]], [[YMEP.Yukawa.trace_fritzsch]], [[YMEP.Yukawa.zero_entries]], [[YMEP.Yukawa.diagonal_entry_nonzero]], [[YMEP.Yukawa.no_exact_eigenvalues]], [[YMEP.Yukawa.yukawa_roundtrip]].

**E.9 Core models.** Two versions of the core model of a knot were compared. In both the core speed at the core radius is $c$ ($V_p(r_c)=c$). In the first the circulation ratio is $\kappa/\kappa_0=N$ and the field has the dimension of mass; in the second the core radius is the Compton length $r_c=\hbar/(mc)$, the circulation is $2\pi\hbar/(Nm_0)$, the ratio is $\kappa/\kappa_0=1/N$, and the field is dimensionless. Every $N$ is a product of coprime factors, the self-linking of the trefoil is certified, and $N_\mu$, $N_\tau$ are bounded.

> **Formal verification:** [[YMEP.TopologicalDefect.v1_m0_gp_inverse]], [[YMEP.TopologicalDefect.core_speed]], [[YMEP.TopologicalDefect.v1_circulation_ratio]], [[YMEP.TopologicalDefect.v2_core_is_compton]], [[YMEP.TopologicalDefect.v2_core_speed]], [[YMEP.TopologicalDefect.v2_circulation]], [[YMEP.TopologicalDefect.circulation_mass_form_v2gp]], [[YMEP.TopologicalDefect.v2_circulation_ratio]], [[YMEP.TopologicalDefect.dim_gp_v1]], [[YMEP.TopologicalDefect.dim_gp_v2]], [[YMEP.TopologicalDefect.dim_field_v1]], [[YMEP.TopologicalDefect.dim_field_v2]], [[YMEP.TopologicalDefect.every_N_is_coprime_product]], [[YMEP.TopologicalDefect.selfLinking_trefoil]], [[YMEP.TopologicalDefect.N_muon_bounds]], [[YMEP.TopologicalDefect.N_tau_bounds]].

**E.10 Tables of the elementary-particle script.** The ghost list, the locked class, the mass-over-$m_0$ ratio, the breather mass, the free-class mass at slip zero, the muon prediction, the relative-$\sigma$ closeness and the override values of the offsets are checked against the program output.

> **Formal verification:** [[file:YMEP/TpcmElementary.lean]], [[YMEP.Tpcm.xiTpcm_eq]], [[YMEP.Tpcm.locked_class]], [[YMEP.Tpcm.mass_over_m0]], [[YMEP.Tpcm.breather_mass]], [[YMEP.Tpcm.free_eq_slip_zero_sector]], [[YMEP.Tpcm.muon_pred]], [[YMEP.Tpcm.m0_vs_muon_over_207]], [[YMEP.Tpcm.sigmaRel_close]], [[YMEP.Tpcm.exact_delta_vs_cport]].

---

## Appendix F: Index of Lean files

The project `lean/YMEP` contains 125 Lean source files. The new strand reduction, cyclic variational normalization, nonlinear lattice comparison and normalized evidence are in [[file:YMEP/TwistReduction.lean]], [[file:YMEP/CyclicPhaseReduction.lean]], [[file:YMEP/LatticeContinuum.lean]], [[file:YMEP/JointEvidence.lean]] and [[file:YMEP/CountableJointEvidence.lean]]. The nonlinear strand reduction and its field maps are in [[file:YMEP/NonlinearBoundary.lean]], [[file:YMEP/NonlinearConnection.lean]], [[file:YMEP/KinkDarboux.lean]] and [[file:YMEP/KinkZeroMode.lean]]. The global nonlinear minimum, controlled gradient action, nonlinear covariant lift and energy-derived lattice variation bound are in [[file:YMEP/KinkVariational.lean]], [[file:YMEP/WeightedFraming.lean]], [[file:YMEP/CovariantSigmaBridge.lean]] and [[file:YMEP/LatticeCoercivity.lean]]. The original-lattice topological comparison and recovery bound are in [[file:YMEP/LatticeBogomolny.lean]]. The moving-frame connection and its variable-connection circle spectrum are in [[file:YMEP/GeometricNormalConnection.lean]] and [[file:YMEP/NormalConnectionHolonomy.lean]]. Original-action residual bounds and centred field convergence are in [[file:YMEP/KinkResidual.lean]] and [[file:YMEP/LatticeResidual.lean]]. Actual original-chain minima and energy-selected centres are in [[file:YMEP/LatticeAdmissibility.lean]]. Their two-sided residual matching, automatic domain coverage and full compact affine-field convergence are in [[file:YMEP/LatticeTwoSided.lean]]. The original finite-chain Hessian, stationary endpoint class and continuum Darboux-form consistency are in [[file:YMEP/LatticeHessian.lean]]. The finite-width modulus metric and controlled internal-gradient action are in [[file:YMEP/KinkModuli.lean]]. Its actual normal-orientation endpoint operator is in [[file:YMEP/NormalEndpoint.lean]]. The actual companion-frame connection, vertex transport and finite-width profile map are in [[file:YMEP/CompanionFrame.lean]]. The files of the cosmic-birefringence angle are part of a separate paper: [[file:YMEP/Birefringence.lean]], [[file:YMEP/BirefringenceV2.lean]]. The glueball is not an elementary particle and is not a row of this paper; its files are listed for completeness: [[file:YMEP/GlueballSources.lean]].

Six companion framing dependencies are source-ported under EP's compiler: [[file:proofs/mesh_ab_shell_growth.lean]], [[file:proofs/mesh_convergence.lean]], [[file:proofs/mesh_dimensionless_invariants.lean]], [[file:proofs/mesh_framed_cycle.lean]], [[file:proofs/mesh_hex_winding.lean]], [[file:proofs/mesh_winding.lean]]. Their actual site/frame/rate definitions are unchanged; explicit fundamental-group path adapters accommodate the compiler/library version. The guarded verifier checks exact source correspondence and the types and transitive axioms of all public ported theorems.

Files by section. §1–§2: [[file:YMEP/SectorCost.lean]], [[file:YMEP/HelicityMass.lean]], [[file:YMEP/HelicityVariational.lean]], [[file:YMEP/WindingSpectrum.lean]], [[file:YMEP/HelicityCompatibility.lean]], [[file:YMEP/NormalDiskEnergy.lean]], [[file:YMEP/NormalEPBridge.lean]], [[file:YMEP/FramingMinimum.lean]], [[file:YMEP/KronBoundary.lean]], [[file:YMEP/SubdivisionBoundary.lean]], [[file:YMEP/BoundaryPhase.lean]], [[file:YMEP/BeltramiObstruction.lean]]. §3: [[file:YMEP/MeshIntegers.lean]]. §4: [[file:YMEP/Inputs.lean]], [[file:YMEP/V2Constants.lean]], [[file:YMEP/HeatKernelBridge.lean]], [[file:YMEP/AlphaStructure.lean]], [[file:YMEP/YMScales.lean]], [[file:YMEP/Transmutation.lean]], [[file:YMEP/OperatorStructures.lean]], [[file:YMEP/PlanckConvention.lean]], [[file:YMEP/RadiativeBridge.lean]], [[file:YMEP/ResidualDerivations.lean]], [[file:YMEP/M0FirstPrinciples.lean]], [[file:YMEP/M0Numerics.lean]], [[file:YMEP/V2Chain.lean]]. §5: [[file:YMEP/AlexanderStability.lean]], [[file:YMEP/StabilityPhase.lean]], [[file:YMEP/OddSpectrum.lean]], [[file:YMEP/NLocked.lean]]. §6: [[file:YMEP/StrandMass.lean]], [[file:YMEP/StrandEquation.lean]], [[file:YMEP/StrandEnergy.lean]], [[file:YMEP/FKBridge.lean]], [[file:YMEP/PNBridge.lean]], [[file:YMEP/BreitWigner.lean]], [[file:YMEP/AlphaParams.lean]], [[file:YMEP/CrystalDerivations.lean]], [[file:YMEP/CrystalParamsNumerics.lean]], [[file:YMEP/PhaseSlip.lean]], [[file:YMEP/SlipTerms.lean]], [[file:YMEP/PhaseEvaluation.lean]], [[file:YMEP/BackReaction.lean]], [[file:YMEP/ExtendedPhaseSlip.lean]], [[file:YMEP/LeptonClosure.lean]], [[file:YMEP/LeptonBoundary.lean]], [[file:YMEP/HandTypedDeltas.lean]]. §7: [[file:YMEP/LeptonCirculant.lean]], [[file:YMEP/LeptonPhase.lean]], [[file:YMEP/KoideQ.lean]], [[file:YMEP/ParticleN.lean]], [[file:YMEP/NearestLineML.lean]], [[file:YMEP/HeavyCandidates.lean]], [[file:YMEP/Identification.lean]], [[file:YMEP/Margins.lean]], [[file:YMEP/MarginRows.lean]], [[file:YMEP/BallRows.lean]]. §7.5: [[file:YMEP/NeutrinoApprox.lean]], [[file:YMEP/NeutrinoSeesaw.lean]], [[file:YMEP/NeutrinoPell.lean]], [[file:YMEP/NeutrinoTiling.lean]], [[file:YMEP/NeutrinoScale.lean]]. §8: [[file:YMEP/Mirror.lean]]. §9: [[file:YMEP/ModelSelection.lean]], [[file:YMEP/StatsV2.lean]], [[file:YMEP/StatsD14.lean]], [[file:YMEP/CovChi2.lean]], [[file:YMEP/CovPhysical.lean]], [[file:YMEP/NullFactors.lean]], [[file:YMEP/Rows12.lean]], [[file:YMEP/PDG2025.lean]]. §10: [[file:YMEP/GhostSpectrum.lean]], [[file:YMEP/GhostConfigurations.lean]]. Audit 4 certificates (§§6.6, 9.7, 10.3): [[file:YMEP/Audit4Checks.lean]]. Appendices: [[file:YMEP/BallArith.lean]], [[file:YMEP/TrigEnclosure.lean]], [[file:YMEP/SlipNumerics.lean]], [[file:YMEP/ScanCPort.lean]], [[file:YMEP/RngChi2.lean]], [[file:YMEP/PDGInputs.lean]], [[file:YMEP/ContextData.lean]], [[file:YMEP/PreDraftChecks.lean]], [[file:YMEP/V2Checks.lean]], [[file:YMEP/FigureData.lean]], [[file:YMEP/BuildPipeline.lean]], [[file:YMEP/Units.lean]], [[file:YMEP/HandTypedAudit.lean]], [[file:YMEP/TFPTClosure.lean]], [[file:YMEP/TFPTUnique.lean]], [[file:YMEP/E8Data.lean]], [[file:YMEP/MobiusEnergy.lean]], [[file:YMEP/KnotEnergy.lean]], [[file:YMEP/LoopEnumeration.lean]], [[file:YMEP/Braid.lean]], [[file:YMEP/Helon.lean]], [[file:YMEP/Yukawa.lean]], [[file:YMEP/TopologicalDefect.lean]], [[file:YMEP/TpcmElementary.lean]].


---

## Appendix G: Explicit normalization and error formulas

### G.1 Electron closure and convergence

Put $a_\alpha=\alpha/(2\pi)$ and use the tension of §6.3. The coefficients left implicit in §6.5 are
$$A=a_\alpha\left[1+\xi\frac{\ln10}{2\pi}\left(1-\frac1{207}\right)\right],\qquad B=a_\alpha\xi,$$
$$\delta_e(R)=A-B\ln R,\qquad F(R)=\frac{207}{1+A-B\ln R}.$$
Thus no measured lepton ratio is needed to evaluate the closure. Differentiation gives
$$F'(R)=\frac{207B}{R(1+A-B\ln R)^2}.$$
On $[200,210]$ the formal enclosure gives $|F'|\le q=1/50000$ and $F([200,210])\subseteq[200,210]$. For $R_{j+1}=F(R_j)$,
$$|R_j-R^*|\le q^j|R_0-R^*|\le10q^j,$$
so three steps give $|R_3-R^*|\le8\times10^{-14}$. Then $m_e^{\rm model}/m_0=1+\delta_e(R^*)$, $m_\mu^{\rm model}/m_e^{\rm model}=R^*$ and $A_F=\sqrt{3/4}/(\xi R^*)$ are all consequences of the same closure.

**Formal verification:** [[YMEP.Lepton.Ac]], [[YMEP.Lepton.Bc]], [[YMEP.Lepton.F_lipschitz]], [[YMEP.Lepton.Rstar_apriori]], [[YMEP.Lepton.three_iterations_close]].

### G.2 Elastic-chain normalization and the pinning barrier

For $g>0$ and the normalized chain coordinate $x$ used by the continuum action, the kink profile is $\varphi_g(x)=4\arctan\exp(x/\sqrt g)$. Its energy follows directly:
$$\frac g2(\partial_x\varphi_g)^2=2\operatorname{sech}^2(x/\sqrt g),\qquad 1-\cos\varphi_g=2\operatorname{sech}^2(x/\sqrt g),$$
$$E_k=4\int_{-\infty}^{\infty}\operatorname{sech}^2(x/\sqrt g)\,dx=8\sqrt g.$$
With the chain normalization $a_s=2\pi$ and propagation speed $c_s=a_s\sqrt g$, its inertial mass is
$$m_k=\frac{E_k}{c_s^2}=\frac{2}{\pi^2\sqrt g}.$$
Here $c_s$ is the chain propagation speed, distinct from the neutral-sector coupling denoted $c$ in §7.5. This is a chain normalization identity, not an extra numerical input to the mass quantum.

The wide-kink Peierls–Nabarro expression represented in the formal artifact is
$$E_{\rm PN}^{(0)}(g)=\frac{32\pi^2g}{\sinh(\pi^2\sqrt g)}\left(1+\frac1{2\pi^2g}\right)>0.$$
For every $g>0$ this expression obeys
$$E_{\rm PN}^{(0)}(g)>64\pi^2g\,e^{-\pi^2\sqrt g}\left(1+\frac1{2\pi^2g}\right),$$
because $\sinh u<e^u/2$. Its use as a physical barrier approximation requires a wide kink; positivity of the expression does not remove that regime assumption. The normalized disregistry of width $\ell$ is $p_\ell(x)=1/2+\arctan(x/\ell)/\pi$ (§6.2), giving
$$\delta_{\rm PN}(N)=-2[1+\alpha(N_c+\pi)]\,[p_N(N_c)-1/2].$$

**Formal verification:** [[YMEP.FK.kink_energy_g]], [[YMEP.FK.kink_mass_bk]], [[YMEP.StrandEq.pnBarrier0]], [[YMEP.StrandEq.pnBarrier0_pos]], [[YMEP.StrandEq.pnBarrier0_gt_exp]], [[YMEP.StrandEq.deltaPN_eq_profile]].

### G.3 A shared scale as a nuisance parameter

Write $u_i=r_i/\sqrt{D_i}$, $\rho_i=v_i/\sqrt{D_i}$, $A=1+\sum_i\rho_i^2$ and $B=\sum_i\rho_i u_i$. The Gaussian penalty for a common scale displacement $\lambda$ is
$$F(\lambda)=\sum_i(u_i-\lambda\rho_i)^2+\lambda^2=A\left(\lambda-\frac BA\right)^2+\sum_i u_i^2-\frac{B^2}{A}.$$
Hence $\lambda_*=B/A$ and $\chi^2_{\rm cov}=F(\lambda_*)$. This is the scalar form of the Sherman–Morrison result of §9.3 and explains why the uncertainty of $G$ cannot be treated as twelve independent fluctuations. Marginalizing the Gaussian nuisance introduces the $A^{-1/2}$ normalization factor derived and formalized in §9.3.1, where normalized evidence is obtained by combining the measurement densities with a specified assignment probability law.

**Formal verification:** [[YMEP.CovChi2.Fp_eq]], [[YMEP.CovChi2.chi2_eq_Fp_opt]], [[YMEP.Stats14.sherman_morrison_chi2]].

### G.4 Scope of the spectrum comparison

The quark inputs are renormalized masses in the conventions of the source tables: light quarks in the $\overline{\rm MS}$ convention at $2$ GeV and charm and bottom at their own running-mass scales. They are not masses of isolated observable quarks. The top entry is a direct-reconstruction comparison. A mass-generation model must eventually specify its matching to these schemes; the arithmetic agreement in Table 3 uses the tabulated numbers without deriving that matching. The photon and gluons are not massive rows of the comparison, and the present calculation does not derive their gauge dynamics or the full Standard Model interaction Lagrangian. The neutrino comparison concerns mass-squared differences, not three independent absolute-mass measurements.
