# 有界源势的能带逼近，为什么最坏误差是二次阶？

[英文论文（PDF）](bloch_short_proof.pdf) · [Lean 主定理](../BlochApprox/ND/Sharp.lean) · [证明与源码对照](guide.md)

先对周期源势 $U$ 做卷积平滑，再把平滑后的势 $G\ast U$ 放进 Schrödinger 算子。假设源势的幅度始终不超过 $M$，现在只能调节每个方向上次数不超过 $p$ 的傅里叶系数。每升一阶，都可以把全部系数从头优化。究竟能把目标能带拟合到多好？

**对任意固定的 $N\ge1$，先对每个可实现目标做全局最优拟合，再取最坏目标，前 $N$ 条能带的 RMS 误差恰为 $\Theta(p^{-2})$。** 同一个目标能在所有阶数上给出下界，甚至可以只看第一条能带在两个区域里的平均值。

## 模型与量词

取任意维数 $d\ge1$、任意可逆倒格基矩阵 $B\in GL_d(\mathbb R)$ 和 $c,M>0$。单位环面的体积归一化。取实值、非常数、积分为一的 $C^1$ 核 $G$，允许核变号。所有满足 $|U|\le M$ 的实值可测源势组成集合 $\mathcal U$。其中傅里叶支撑落在 $[-p,p]^d$ 内的源势组成 $\mathcal U_p$。

在平面波基 $e_j(x)=\exp(2\pi i j\cdot x)$ 上，动能对角元为 $c\lVert Bj+k\rVert^2$。势能在位置空间中按 $G\ast U$ 乘法作用。算子的所有平面波模式都保留。阶数 $p$ 只限制平滑之前的源势。

令 $\Omega$ 为第一布里渊区。任取正体积可测子集 $O\subseteq\Omega$，允许 $O$ 的内部为空。将能量从低到高按重数排列，取前 $N$ 条带，定义

$$
R_{N,O}(U,V)^2=\frac{1}{N|\Omega|}\sum_{n=1}^N
\int_O |E_n(U,k)-E_n(V,k)|^2\thinspace \mathrm{d}k.
$$

分母用整个布里渊区的体积。把各可实现目标的最优误差取上确界，记为

$$
\mathcal E_{N,O}(p)=
\sup_{W\in\mathcal U}\inf_{U\in\mathcal U_p} R_{N,O}(U,W).
$$

[`sharp_sandwich_c1`](../BlochApprox/ND/Sharp.lean) 证明，对任意 $\varepsilon>0$，可以先选出一个固定目标 $V\in\mathcal U$ 和 $a>0$，且 $0<\int(M-V)<\varepsilon$。此后对每个 $N\ge1$，存在 $C_N>0$，使所有整数 $p\ge0$ 都满足

$$
\frac{a}{\sqrt N(p+1)^2}
\le\inf_{U\in\mathcal U_p}R_{N,O}(U,V)
\le\mathcal E_{N,O}(p)
\le\mathcal E_{N,\Omega}(p)
\le\frac{C_N}{(p+2)^2}.
$$

- 目标源势可以在 $L^1$ 意义下任意接近常数 $+M$。下界常数可以随晶格、窗口、核、物理参数及 $\varepsilon$ 改变。
- 若各坐标的纯二阶偏导连续，[`sharp_sandwich`](../BlochApprox/ND/Sharp.lean) 的上界常数可以同时独立于 $N,B,c$，无须另设混合偏导条件。
- 下界有 $1/\sqrt N$ 因子。若 $N$ 也随 $p$ 增长，定理没有给出一致的双侧等价阶。证明允许能带交叉，不要求整个布里渊区有统一带隙。

## 下界为什么能挡住全局重优化？

令 $f=M-U$，所以 $0\le f\le2M$。证明的核心是[一个与能带无关的引理](../BlochApprox/ND/Obstruction.lean)。假设某个光滑观测量在每个最大值处，沿至少一个平移方向的切线有正二阶导数。在斜率不超过 $L$ 的竞争源势上，先把数值夹到幅度区间内部，然后取一步长度约为 $1/(1+L)$ 的平移差。把平移差加回或减去，两个候选都满足幅度上限。二阶差分迫使至少一个方向带来二次阶的增益，竞争源势就离最优值至少有常数倍的 $(1+L)^{-2}$。

关键在于把平移轨道和轨道的切线分开。真正平移源势时，能带保持不变。沿切线走直线时，观测量可以有正曲率。对有限斜率的竞争者，[截平再作差](../BlochApprox/ND/Moves.lean)给出了足够接近切线、正负都可行的两个变化方向。比较用的两个源势只需满足幅度约束。

[能带部分](../BlochApprox/ND/TwoMeans.lean)在 $O$ 内选出三块互不相交的平移区域 $P,P+a,P-a$。实际只需两次测量，分别取 $P$ 和 $Q=(P+a)\cup(P-a)$ 上的第一条能带平均值。区域只依赖 $B,O$。自由最低能级只在选出的紧集上需要有局部间隙，证明从晶格几何推出这一点。

先用自由能量加上常数 $M$，再减去实际的最低带能量。所得差值在 $P$ 上的平均控制源势离上限的总量。用 $Q$ 上的平均减去 $P$ 上的平均，会消去一阶响应。对每个非零倒格模式，二阶响应的系数来自

$$
\frac{1}{\Delta_j(k+a)}+\frac{1}{\Delta_j(k-a)}-\frac{2}{\Delta_j(k)},
\qquad
\Delta_j(k)=c\bigl(|Bj+k|^2-|k|^2\bigr).
$$

分母在三处都为正。选取 $a$ 使所有非零模式都满足 $a\cdot Bj\ne0$，倒数函数的严格凸性就给出正号。Lean 用[隐函数定理](../BlochApprox/ND/Implicit.lean)构造响应分支，再与[真实基态](../BlochApprox/ND/Row.lean)比较，从而证明[二阶公式](../BlochApprox/ND/Response.lean)。把两个观测量组合起来就能应用曲率引理。最后，[Bernstein 型估计](../BlochApprox/ND/Bernstein.lean)把傅里叶次数约束转成斜率约束。

## 上界和两个检验

用[正的三角多项式核](../BlochApprox/ND/Tensor.lean)平均任意源势，既保留幅度约束，又得到合规的有限阶源势。固定 $N$ 时，变分原理允许只看动能有统一上限的试探态。平移距离为 $s$ 时，势的一阶变化是 $O(|s|)$，波函数在 $L^2$ 中的变化也是 $O(|s|)$。两个变化相乘，[能量二阶差分](../BlochApprox/ND/Expectation.lean)就有 $O_N(s^2)$ 上界。因此固定 $N$ 只需 $C^1$ 核。若纯二阶偏导连续，可以直接控制平滑势的一致误差，同时控制全部本征值。

- **一个平均值。** 当 $G\ge0$ 时，任意一条有序能带的单个概率加权平均都能由[常数源势精确匹配](../BlochApprox/ND/Exact.lean)。上述两个普通区域平均值已经能检测到二次阶下界。
- **只剩三个频率。** 取 $G(x)=1+\alpha\cos(2\pi j\cdot x)$，其中 $j\ne0$ 且 $\alpha\ne0$。平滑后的势最多保留 $0,\pm j$。此时[最坏误差仍是二次阶](../BlochApprox/ND/Cosine.lean)。即使最终势中根本没有更高频的尾项，平滑前的幅度约束仍然会限制拟合精度。

若把频率约束换成各坐标的 Lipschitz 斜率不超过 $L$，固定 $N$ 时[最坏误差](../BlochApprox/ND/SlopeSharp.lean)也恰为 $\Theta(L^{-2})$。

## 误差能否趋于零？

把全体可实现能带记为 $S$，把有限阶可实现能带记为 $S_p$。两个集合都是紧集，最优拟合确实存在。对任意平方可积的目标曲线 $T$，有

$$
d(T,S_p)\longrightarrow d(T,S).
$$

所以[误差趋零的充要条件](../BlochApprox/ND/Ambient.lean)是 $T\in S$。对于任意给定的阶数，最坏可实现目标误差等于两集合的 Hausdorff 距离，也等于任意目标中由截断带来的最大额外误差。常数目标源势从零阶起就能精确拟合，另有[无穷多个不同目标](../BlochApprox/ND/Infinite.lean)达到最坏收敛阶。

## 平移曲率与二次增长

[抽象引理及反例的完整说明](curvature.md)给出了两个可以同时使用的推广。平滑核只需属于 $W^{1,1}$，即核和一阶弱偏导都可积。源的总质量可以固定，也可以限制在给定闭集里。[`maximum_gap`](../BlochApprox/ND/MassGap.lean) 证明了最大值的存在性和有限斜率下界。曲率条件需要在所选质量约束下的每个最大点成立。能带定理仍采用上文的核假设。

[一维反例](../BlochApprox/ND/Counterexample.lean)说明有限斜率下界与二次增长的区别。取 $0\le f\le1$ 和 $G(x)=1+\alpha\cos(2\pi x)$，其中 $0<|\alpha|<1$。令 $v=G\ast f$，记 $m=\int v$ 和 $b=2\widehat v(1)/\alpha$。考虑平移不变的泛函

$$
J(v)=|b|^2-\left(\frac{\sin(\pi m)}{\pi}\right)^2-(m-1/2)^4.
$$

最大值为零。每个最大点处沿平移切线走直线的二阶导数均为 $8$，所以斜率为 $L$ 的竞争者至少损失常数倍的 $(1+L)^{-2}$。另一方面，取长度为 $1/2+\delta$ 的区间指示函数，其中 $0<\delta\le1/2$。[精确计算](../BlochApprox/ND/QuarticDistance.lean)表明，到所有最优源的最小 $L^1$ 距离为 $\delta$，目标损失仅为 $\delta^4$。即使要求竞争源光滑，仍能同时违反源空间和场空间里的局部二次增长估计。

反例允许质量变化。固定质量下是否具有二次增长，还需要另行分析。

## 来源与验证

[Bakhta、Ehrlacher 和 Gontier（2020），第 4.1 节](https://www.numdam.org/item/10.1051/cocv/2019031.pdf#page=13)已在一维逆 Hill 问题中优化有限阶势的全部傅里叶系数。本项目研究平滑前的有界源势、连续准动量窗口和完整算子，估计每一阶全局重优化后的最优误差。两者的模型与结论不同。更多来源见[证明导读](guide.md)、[早期二维高斯证明](proof.md)和[参考文献](references.bib)。

研究问题和方向由人提出并把握，数学推导和 Lean 证明主要由 AI 完成。[README](../README.md#check-the-proof) 给出了复核命令。Lean 检查形式命题及其推导，文献优先权需要独立判断。
