# 周期 Schrödinger 算子前 $N$ 个本征值函数的最优逼近阶

给定一族有界周期函数，把每个函数先作高斯平滑，再加到自由算子上。观察前 $N$ 个本征值随准动量的变化。如果只允许使用每个坐标方向上次数至多为 $p$ 的三角多项式，同时保持原来的幅度上限，整族谱函数能逼近到什么程度？

对任意固定的正整数 $N$，两族谱函数之间的 **Hausdorff 距离恰为 $\Theta(p^{-2})$**。下界允许在每一阶重新选择全部傅里叶系数。存在同一个有界函数，能同时给出所有阶数、所有正整数 $N$ 的下界。

## 数学模型

在归一化二维环面 $\mathbb T^2$ 上，取 $B\in GL_2(\mathbb R)$ 和任意 $c,M,\sigma>0$。用 $\mathcal U$ 表示满足 $|U|\le M$ 的可测实函数类，用 $\mathcal U_p$ 表示其傅里叶支撑包含于 $[-p,p]^2$ 的子类。对 $B\mathbb Z^2$ 第一布里渊区中的准动量 $k$，在 $\ell^2(\mathbb Z^2)$ 上定义

$$
(H_U(k)\psi)_j=c\lVert Bj+k\rVert^2\psi_j+
\sum_{m\in\mathbb Z^2} e^{-\sigma^2\lVert Bm\rVert^2/2}\widehat U(m)\psi_{j-m}.
$$

阶数 $p$ 限制高斯平滑前的函数。每个 $p$ 对应的算子都保留全部傅里叶模式。[周期 H² 定义域](../BlochApprox/BlochSobolev.lean)和[动能算子在平面波上的作用](../BlochApprox/FourierDifferential.lean)也已用 Lean 验证。

把前 $N$ 个按重数排序的本征值函数记作 $F_N(U)$，用第一布里渊区的归一化勒贝格测度 $\mu$ 定义均方根范数

$$
\lVert f\rVert_N^2=\frac1N\sum_{i=1}^N\int |f_i(k)|^2\thinspace d\mu(k).
$$

令 $\mathcal S_N=F_N(\mathcal U)$，并令 $\mathcal S_{N,p}=F_N(\mathcal U_p)$。记 $D(T)$ 和 $D_p(T)$ 分别为 $T$ 到上述两个集合的距离。

## 逐阶估计

对每个 $\varepsilon>0$，存在 $V\in\mathcal U$ 和 $a>0$，满足 $0<\int_{\mathbb T^2}(M-V)<\varepsilon$，并且对所有 $N\ge1$ 和 $p\ge0$ 同时成立

$$
\begin{aligned}
\frac{a}{\sqrt{N}(p+1)^2}
&\le D_p(F_N(V))\\
&\le d_{H,N}(\mathcal S_N,\mathcal S_{N,p})\\
&=\sup_{T\in L^2(\mu;\mathbb R^N)}\big(D_p(T)-D(T)\big)\\
&\le\frac{C}{(p+2)^2}.
\end{aligned}
$$

上界可取

$$
C=\frac{\pi^2 M}{2}
\left(\sum_{m\in\mathbb Z^2}\lVert m\rVert^4 e^{-\sigma^2\lVert Bm\rVert^2}\right)^{1/2}.
$$

下界常数 $a$ 可以依赖参数和所选的 $V$。证明允许本征值交叉和简并，也允许多条并列最短向量。结论针对从最低本征值开始的前 $N$ 项联合误差。单独选取一个高阶本征值，或让 $N$ 随 $p$ 增长，需要另行研究。

## 误差何时趋于零

对任意给定的平方可积谱函数组 $T$，最小距离 $D_p(T)$ 单调下降到 $D(T)$。因此

$$
\lim_{p\to\infty}D_p(T)=0
\quad\Longleftrightarrow\quad
\exists U\in\mathcal U,\ F_N(U)=T\quad\text{在 }L^2\text{ 中成立}.
$$

例如，常函数产生的谱从 $p=0$ 起误差就为零。另一方面，每个固定的 $N$ 都有无穷多个不同的谱函数组，其距离恰以 $p^{-2}$ 的阶趋于零。

## 下界的关键

上界用非负、积分为一的三角多项式核保持幅度上限，再用极小极大原理控制全部有序本征值。证明下界时，需要同时排除每一阶的所有其他多项式选择。

证明在准动量空间选取两个正测度区域，用最低本征值在两个区域的平均构造一个泛函。泛函在完整函数类上有极大者 $V$。对每个有限阶多项式，若泛函值已接近最大值，就能沿某个坐标方向平移经过截平的函数，构造两个仍然满足幅度界的扰动。平移量为 $\ell/(p+1)$。

从无限维基态方程直接估计对称二阶差分，可以证明至少一个扰动使泛函值增加至少 $c_0/(p+1)^2$，其中 $c_0>0$ 与 $p$ 无关。泛函对最低本征值的均方根距离是 Lipschitz 连续的，因而泛函值的差给出了整个区域上的距离下界。其余 $N-1$ 项加入平方和后，仅需计入归一化因子 $1/\sqrt N$。

参见[完整证明导读](proof.md)、[Lean 主定理](../BlochApprox.lean)、[逐阶双边界](../BlochApprox/GeneralSharpness.lean)、[对所有多项式的下界](../BlochApprox/GeneralObstruction.lean)及[零误差判据](../BlochApprox/ProfileLimit.lean)。

## 本地验证

安装 Git 和 [elan](https://github.com/leanprover/elan) 后，在仓库根目录依次运行

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[公理检查](../Audit.lean)会输出主定理和依赖的公理。如果定理依赖 `propext`、`Classical.choice`、`Quot.sound` 之外的公理，检查会失败。
