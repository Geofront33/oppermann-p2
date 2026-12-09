# 奥珀曼半区间中的素数或两个不同素数的乘积

对每个整数 \(n\ge2\)，开区间
\[
I_-(n)=(n^2,n(n+1)),\qquad
I_+(n)=(n(n+1),(n+1)^2)
\]
各含一个素数或两个不同素数的乘积。下文把这两类数统称为 \(P_2\)。[英文预印本](../oppermann-p2-journal/paper.pdf) · [当前 Lean 主定理](generated/current/FourRegimeVerified988.lean)

当前证明记 \(X=n^2+2n\)、\(h=\log_2X\)、\(W_n=2\lfloor n/2\rfloor\)。在 \(h<78\) 时用素数窗口和间隔构造。在 \(78\le h<524\) 时用停筛计数，在 \(524\le h<800\) 时用固定检查点，分别得到每侧 \(\lceil W_n/3421467\rceil\) 和 \(\lceil W_n/1411829\rceil\) 的下界。D9 证书桥承担 \(800\le h<988\) 的覆盖，统一解析计数从 \(h=988\) 开始。 [有限筛](generated/current/FiniteThrough800.lean) · [D9 桥](generated/current/D9Bridge800To1000.lean) · [解析计数](generated/current/D9Count988.lean) · [独立审计](../audit/source_replay/Audit988.lean)

## 早期证明记录

下文保留早期 99 行有限桥和 D9 接合的推导。 [早期 Lean 入口](OppermannP2/Analytic/VerifiedTarget.lean)

令
\[
 X_*=(n+1)^2-1,\qquad s=128\log_2(n+1),\qquad
 r=\lfloor n/2\rfloor,\qquad W_n=2r.
\]
左端点 \(A\) 取 \(n^2\) 或 \(n(n+1)\)。三角权
\(w_A(m)=2(1-|m-A-r|/r)_+\) 的正支撑满足 \(A<m<A+W_n\)，因而严格落在相应半区间内。对无权筛，两个整数区间分别写为 \((n^2,n(n+1)-1]\) 和 \((n(n+1),X_*]\)，其长度分别为 \(n-1\) 和 \(n\)。

证明使用三个经核验的范围。初段与有限桥用整数幂 \((n+1)^{128}\) 比较闭端点，高段用 \(X_*^4\) 比较半开带。解析素数估计使用 Schoenfeld 的显式界，所需普通黎曼猜想由 Alpöge 的定理及其紧凑 Lean 版本供应。 [上游定理与冻结版本](FORMALIZATION.md#有限段与总接合的冷重放来源) · [独立核验说明](https://math.mit.edu/~drew/shortgrh/)

## 初段

初始素数窗口把两侧见证接到 \(n=549\,756\,376\,928\)。一个窗口保证对其中的整数 \(t\)，下一素数 \(q\) 满足 \(t<q\le t+D\)。取 \(t=\lfloor A/p\rfloor\)，若先选出的素数 \(p\) 满足 \(pD<n\)，则
\[
 A<pq\le p\lfloor A/p\rfloor+pD<A+n.
\]
这同时适用于两侧。窗口本身由已证素数、端点和相邻间隔核验。 [素数窗口](OppermannP2/InitialLastWindowExtension.lean)

Greaves 型筛先接到 \(2^{55}-1\)，再接到 \(2^{102}-1\)。联合筛的连续证明依次到评分 \(22636\)、\(26416\) 和 \(26600\)。其中有限 \(\psi\) 估计用 \(2^{29},2^{30}\) 处的素数与素幂证书核验，较高分箱用倒数素数和及中心化 Abel 求和定价。五列递推提供实际标记上界。将其闭高度行接到评分 \(29504\)，得到所有 \(n\ge2\) 且 \((n+1)^{128}\le2^{29504}\) 的见证。 [Greaves 接合](OppermannP2/Analytic/GreavesInitialVerified.lean) · [连续初段定理](OppermannP2/Analytic/SchoenfeldJointFiveNarrowExtension.lean)

## 有限筛过渡段

99 个闭高度行覆盖 \(29504\le s\le31296\)。取包含 \(s\) 的一行 \([\ell,h]\)，令 \(Q=2^{43}\)、\(Y=h-400\)、\(J=2h\)、\(\lambda=3Y-J\)。这一行的两侧都从相同的已核验轮筛和粗筛界出发。对支撑中没有小于 5793 的素因子的数，用 \(\lambda\) 作基准，以其素因子的标记扣除保证至少有三个不同素因子的平方自由整数净权非正。重复因子的正贡献另计。 [逐点判据](OppermannP2/HalfJointCriterion.lean) · [行覆盖](OppermannP2/HalfTerminalQuadraticExtendedCover.lean)

设 \(P_j(u)\) 和 \(M_j(u)\) 是筛阶段 \(j\) 在地址 \(u\) 的硬筛和标记上界。固定行宽 \(w=h-\ell\)，当可读地址 \(u\) 不小于请求地址 \(t=33537-\ell+k\) 时，整数报价来自 \(M_j(u)+(w+u-t)P_j(u)\)，其中 \(k\) 是素因子评分箱。核验同时检查该读数适用的筛阶段和地址。将有向报价乘倒数素数质量，可上界该行的总标记费用。 [实际报价归约](OppermannP2/Analytic/FinalStock64Reduction.lean)

- 素因子评分到 5632 的费用来自已核前缀。主项分子有 \(YP+C\) 的共同形式，单调变差用端点相减。
- 评分 5633 到 8704 用同址的硬筛和标记割线定价，\(M+wP\) 的主项可用三个整数矩累加。阶段 2336 的归档状态接续 64 个阶段，核验这段所用的物理读数。
- 自 8705 起的尾部报价共用 22,238 个地址。非种子硬筛读数由固定地址单调性与相等的检查点夹住。两个共用倒数矩原点给出各行的总尾费。

设 \(F_i,T_i\) 分别为头尾费用的有限证书上界，\(S_i\) 为重复因子扣除上界，\(B_i\) 为已乘进 \(\lambda/Y\) 并向下取整的粗筛下界。在两个半区间的同一归一化下，全部行核验
\[
 B_i\ge F_i+14\,000+T_i+S_i+1\,127\,307 .
\]
真实标记和不超过 \(F_i+14\,000+T_i\)。严格余量确保两侧各有一个 \(P_2\)。 [头费接合](OppermannP2/Analytic/Stock64GroupedHeadReduction.lean) · [余量核验](OppermannP2/Analytic/Stock64TargetReduction.lean) · [共用估计](TERM-QUADRATIC.md#99-行的共同估计)

### 每侧的计数下界

粗筛存活的 \(m=p^2d\) 同时满足 \(p\) 和 \(d\) 与 \(W=210\) 互素。令 \(\rho=\varphi(W)/W=48/210\)。固定 \(p\) 后，余因子数至多为 \(\rho W_n/p^2+48\)。对 \(p\) 求和时仍保留互素条件。按每个剩余类的前一周期做积分，有
\[
 \sum_{\substack{k\ge x\\(k,W)=1}}\frac1{k^2}\le\frac{\rho}{x-W}\quad(x>W).
\]
用 \(128\log_2 p-800\) 的二进阈值估计，得到共同平方系数
\[
 C_W=\rho^2\left(\frac{864}{5793-W}+\frac{256}{8192-W}\right)
 =\frac{88807424}{9098382475}.
\]
余因子计数中的端点误差在归一化后可用一个整数单位支付。与原来的系数 \(192/10000\) 比较，取整后的平方扣除统一至少减少 \(5\,374\,685\)。因为每个 \(P_2\) 的权至多为 2，且 \(\lambda\le Y\)，两侧各有至少
\[
 \left\lceil\frac{6\,501\,992\cdot 2\lfloor n/2\rfloor}{2^{44}}\right\rceil
\]
个 \(P_2\)。这个推论使用同一套 \(29504\le s\le31296\) 的筛读数。 [双轮平方估计](OppermannP2/HalfTerminalQuadraticDoubleWheel.lean) · [计数定理](OppermannP2/Analytic/Stock64BridgeCounts.lean)

## 高度 489 及以上

三角权在两个半区间上分别平移。D 系列估计以实际半径 \(r\) 设定除数表地址，并保留每侧真实的余因子权。各带核验粗筛下界、标记上界、素数对返还下界及重复因子扣除，得到正筛权。矩形误差使用倒数相位界和三角权傅里叶矩。硬筛表及有向舍入由物理递推核验。 [半区间 D 系列推导](DYADIC-3591.md) · [最初高度带](DYADIC-DEFICIT.md)

将每项证书写为 \(2^a\le X_*^4<2^b\)。从 \(a=1956\) 起，已有覆盖右端 \(c\) 时，满足 \(a\le c\) 的证书可推进到 \(\max(c,b)\)。同一接合引理核验整个列表，接到 \(4\cdot3589\)。此后用已重放的有限 A8/A10 筛表、实际端点误差和显式线性筛的无界分支获得两侧见证。 [连续覆盖](OppermannP2/Analytic/D9ContinuousCoverage.lean) · [半开带接合](OppermannP2/Analytic/D9VerifiedScoreCover.lean) · [尾段估计](OppermannP2/Analytic/HighReciprocalVerified.lean)

## 整数端点接合与复核

若 \((n+1)^{128}\le2^{29504}\)，用初段。若它更大且 \(n<\lfloor\sqrt{2^{489}}\rfloor\)，则 \((n+1)^2\le2^{489}\)，所以 \((n+1)^{128}\le2^{31296}\)，用有限桥。其余 \(n\) 满足 \((n+1)^2>2^{489}\)，由整数性 \(X_*\ge2^{489}\)，用高段。 [全域接合](OppermannP2/Analytic/FinalExtendedReduction.lean)

主定理 \(\texttt{OppermannP2.oppermann\_p2}\) 和计数推论的公理审计均只列出 \(\texttt{propext}\)、\(\texttt{Classical.choice}\)、\(\texttt{Quot.sound}\)。核验脚本检查最终声明、99 行的接合及实际证明依赖。重放使用冻结的 Lean、Mathlib、勒让德筛表和上游解析库。 [主定理审计](data/handoff-2026-12-03/audits/Stock64BridgeWheelCounts.log) · [冷重放来源](FORMALIZATION.md#有限段与总接合的冷重放来源)

## 附录 A：素数间隔法的独立有限范围

这条早期路线给出一项独立的有限覆盖。

Sorenson–Webster 已验证 \(2\le n\le 7.05\times10^{13}\) 时两个半区间分别含有素数。Campbell 的引理 2.1 给出以下素数间隔输入。若 \(2\le x<B=6.8\times10^{19}\)，则存在素数 \(q\) 满足 \(x<q\le x+D\)，其中 \(D=1724\)。两项输入的外部计算沿用原作者的结果。 [Sorenson–Webster](https://antsmath.org/ANTSXVI/papers/SorensonWebster.pdf) · [Campbell，第 2.1 节](https://arxiv.org/pdf/2603.10356)

取 \(N=3.9\times10^{16}\)，设 \(7.05\times10^{13}<n\le N\) 并令 \(t=(n+1)^2/B\)。由于 \(2\le t<B\)，存在素数 \(p\) 满足 \(t<p\le t+D\)。它满足

\[
\frac{Dp}{n}\le
\frac{D}{B}\left(n+2+\frac1n\right)+\frac{D^2}{n}
\le\frac{D}{B}(N+3)+\frac{D^2}{7.05\times10^{13}}<1.
\]

对 \(A=n^2\) 或 \(A=n(n+1)\)，由 \(p>t\) 得 \(A/p<B\)，由 \(Dp<n\) 得 \(A/p>Dn>2\)。再次调用间隔界，选出素数 \(q\) 使 \(A/p<q\le A/p+D\)。于是 \(A<pq\le A+Dp<A+n\)，它落在相应半区间内。由于其中没有整数平方，\(p\ne q\)。

## 附录 B：早期大参数转移

本节保存直接转移勒让德大参数估计的另一条路线。当前全域证明使用上文的连续高段。

以下转移以勒让德半素数稿《A prime or semiprime between consecutive squares》的大参数附录为输入，具体用到 (A2)、(A4)–(A7)、(A10)、(A12)、(A15) 和其后的主项下界。所引版本及筛表收录在预印本的补充材料中。 [勒让德稿件](../oppermann-p2-journal/supplement/legendre-paper.pdf)

对实数 \(x\)，Büthe 的 \(x-\vartheta(x)\le1.95\sqrt{x}\) 在这里采用 \(1427\le x\le10^{19}\)。早期稿件所列的端点 1423 会包含反例 \(x=1426.9\)。筛表调用该界时的参数均至少为 \(2^{22}\)。 [从 1427 起的表述](https://math.dartmouth.edu/~carlp/smoothfinal.pdf#page=6) · [Lean 核验的反例](OppermannP2/Analytic/ExplicitChebyshevButhe.lean)

**结论。** 若 \(n\ge5\times10^{540}\)，则两个半区间各有一个 \(P_2\)。

令 \(L=\log X\)。对上述两种 \(X\)，都有 \(X\ge n^2\)，因此 \(L\ge2490\)。又有 \(A\in[X/2,X]\)，并且

\[
H\ge n-1\ge \frac{99}{100}(n+1)>\frac{99}{100}\sqrt X.
\]

这里第二个不等式只要求 \(n\ge199\)。在筛展开中，模 \(k\) 的倍数计数为 \(\lfloor X/k\rfloor-\lfloor A/k\rfloor\)。用 \(H/k\) 替换该计数并除以 \(HV(z)\) 后，模型只依赖 \(X\)。误差写成两个端点的锯齿函数之差，原稿 (A4)–(A5) 对任意落在 \([X/2,2X]\) 的端点成立。(A6)–(A7) 的归一化误差上界因此至多乘 \(100/99\)。

设 \(z=X^{31/250}\)。带有平方素因子的筛后整数至多有 \(H/(z-1)+2X^{1/3}\) 个。对 \(z\le p\le X^{1/3}\) 逐个数 \(p^2\) 的倍数，每个至多 \(H/p^2+1\) 个。对 \(p>X^{1/3}\) 写成 \(m=dp^2\)，有 \(d<X^{1/3}\)。每个 \(d\) 对应的 \(p\) 都落在 \((n/\sqrt d,(n+1)/\sqrt d)\) 中，至多有一个整数。因 \(V(z)>4/L\)，归一化扣除量至多为

\[
\frac L4\left(\frac1{e^{31L/250}-1}+\frac{200}{99}e^{-L/6}\right)<10^{-6}.
\]

两项均随 \(L\ge2490\) 递减。端点的有理数证书见 [check_bounds.py](check_bounds.py)。

对 \(2490\le L\le8900\)，令 \(c=\lceil(62/125)L/\log2\rceil\)。此时 \(1782\le c\le6369\)，原稿 (A10) 所用各行覆盖 \(1788\le c\le6369\)。对分箱左端 \(i\ge31/250\)，用 Dusart 的两端误差和下端点可能的素数得到

\[
\frac{2}{5(Li)^3}+e^{-Li}
\ \le\ \frac{2/5+24/(Li)}{(Li)^3}
\ <\ \frac5{(2500i)^3}
\ \le\ \frac5{\lfloor2500i\rfloor^3}.
\]

第一个不等式用到 \(e^{Li}\ge (Li)^4/24\)。因此各行仍可使用原来的质量上界。对 \(1782\le c\le1787\)，原稿 (A8) 的两组误差上界随加入的筛素数单调增加，所以可以使用已经处理完 \(1792\) 的检查点。对每个 \(c\) 分别按 (A10) 取等级范围内的最大值，最小下界出现在 \(c=1782\)，为 \(1704298485467/2^{48}>0.00605\)。[check_early_rows.py](check_early_rows.py) 用有理数重算这六行。

(A10) 的原有两组表给出的模型下界分别为 \(1775168195980/2^{48}>0.0063\) 和 \(97404680845/2^{48}>0.00034\)。后一组从 \(c\ge2157\) 开始，此时 \(L>2156\log2/(62/125)>3000\)。

原稿 (A6) 推导中在 \(L=2500\) 检查的两个剩余框比例，都受 \(0.38\cdot0.70 L^2e^{-L/50}\) 控制。这个上界从 \(2490\) 开始递减，而且在 \(2490\) 仍小于 \(1\)，所以 (A6) 的推导覆盖新端点。

为了在低端保住余量，采用原稿的较强密度界 \(V(z)\log z>0.56\)，它也给出上述用到的 \(V(z)>4/L\)。先按 \(H\ge\sqrt X\) 写 (A6)，可把系数 \(L/4\) 换成 \((31/250)L/0.56\)。素数大小比较的傅里叶成本也可用 \(1.5+\tfrac12\log(\lceil z\rceil+3)\le 1.5001+0.062L\)，替代原来的 \(0.064L\)。调整后两个正项的对数导数仍分别不超过 \(5/L-1/58\) 和 \((10/3)/L-1/58\)，所以在 \(2490\) 给出整个第一组的误差上界 \(0.00598\)。第二组从 \(3000\) 开始，原 (A6) 上界 \(0.00001\) 已够。对 \(L\ge8900\)，原稿的无上界分支给出模型下界 \(0.00014584\)，并用 (A7) 给出误差上界。

| 估计分支 | 模型下界 | 按 \(H\ge\sqrt X\) 归一化的误差上界 | 乘 \(100/99\) 并扣除 \(10^{-6}\) 后的余量 |
| --- | ---: | ---: | ---: |
| (A10) 第一组及补算行与 (A6) | \(0.00605\) | \(0.00598\) | \(851/99000000\) |
| (A10) 第二组与 (A6) | \(0.00034\) | \(0.00001\) | \(32561/99000000\) |
| 无上界模型与 (A7) | \(0.00014584\) | \(0.00011055\) | \(311/9375000\) |

因此两个半区间的无平方因子筛后整数中，各有一个使原稿的筛权严格为正。按原稿的逐点权重不等式，至少有三个素因子的无平方因子整数权重均不为正，所以这两个见证各至多有两个素因子。

短区间 \(P_2\) 定理早已推出充分大时的存在性。 [Li 的短区间结果](https://www.sciengine.com/doi/pdf/24f4c4ca33c64e14bb528deed60a9962)
