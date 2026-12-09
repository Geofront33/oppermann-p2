# Lean 形式化

当前发布入口是 `OppermannP2.FourRegimeVerified988.oppermann_p2`。全量源码重放和四项声明审计见[验证报告](../VERIFICATION.md)。 [入口](generated/current/FourRegimeVerified988.lean) · [复现命令](../README.md#build-the-lean-proof-from-source)

## 早期形式化记录

完整定理 `OppermannP2.oppermann_p2 : OppermannP2.Target` 已通过 Lean 内核，公理审计只列出 `propext`、`Classical.choice`、`Quot.sound`。有限筛过渡段采用 99 个评分行，覆盖分数 29504 至 31296。下表保留证明使用的有限证书和解析估计，也列出较早的条件归约。 [完整定理](OppermannP2/Analytic/VerifiedTarget.lean) · [匹配构建](data/handoff-2026-12-03/audits/MatchedColdTarget.md)

`target_of_remaining_bands` 已接入 Lean 验证的初始范围和整个大参数尾段，直接列出其余三个区间和两个切比雪夫前提。 [分段定理](OppermannP2/RemainingBands.lean)

## 全域入口的覆盖优化

整条 D9 路径在同一整数评分轴上检查。对普通整数高度与整数平方根端点各用一个转换，所有有界见证交给 `D9VerifiedScore.covered` 扫描。最终入口在分数 29504 与高度 489 处直接接合初段、有限筛和 D9。 [连续覆盖](OppermannP2/Analytic/D9ContinuousCoverage.lean) · [全域接合](OppermannP2/Analytic/FinalStreamedReduction.lean)

独立导入加载的模块从 29,435 减为 28,823，共减少 612 个。最终路径移出 840 个旧导入，并纳入 228 个新模块。旧调和账和五列短批的构建路径移出后，独立核验仍通过。四个有限筛接口共享倒数素数和定理，聚合导入可省去 559 个模块，并可在移除无界 A8 证书库的搜索路径后直接检查。全域尾段继续使用 A8。 [全域导入审计](data/handoff-2026-12-03/audits/D9CoverageOptimization.log) · [倒数素数和审计](data/handoff-2026-12-03/audits/ReciprocalCoreOptimization.log) · [五列接口审计](data/handoff-2026-12-03/audits/FiveWideCoreOptimization.log)

对原全域入口及其历史接合中的 466 个可转写证书，按当前右端能够接上的候选取最远右端，得到 186 个入口项。每前进一步取最远右端，所得范围包含用同样步数选出的任一可接范围，因此旧证书之间的重叠已不足以再减入口项。继续合并须重算共用筛界。四倍高度 2293–2354 的直接试算将两条 D8 弦拉成一条，最差出现在 2353，净余量为 −7,576,490,291，返还减少 9,107,875,493。

重新分开估计 D7 的两项频段并保留原 D8 返还后，\([2293,2309)\) 和 \([2309,2325)\) 两条新标记带共同替代左侧三条旧带。严格余量分别为 **5,005,794,501** 和 **3,153,925,495**，核验的端点等式从 364 条减到 240 条。右中 \([2335,2347)\) 的 12 次最终余量比较用四个物理边点和两条单调二次式的内端替代。 [两条宽带审计](data/handoff-2026-12-03/audits/CompactD9Separated2293Through2325.log) · [二次式余量审计](data/handoff-2026-12-03/audits/CompactD9QuadraticMargin2335.log)

有限筛阶段 2137–2168 的头部比较共用同一阶段、同一地址的硬筛与标记读数，将 46,772 个行段比较归并为 24,088 个阶段内地址。已用该批替换原前缀中的对应批，仍连续核至阶段 2336。另一项五列筛试验对分数段 \([28320,28344]\) 的六行共用两端割线及短后缀，将头价从 34,530 字减到 11,550 字，Lean 已重新核验实际物理报价与预算。296 行的两端账本已有正试算，全量实际报价仍待核验。 [32 阶段审计](data/handoff-2026-12-03/audits/Rebate800PackedHead2136Through2168.log) · [六行备选证明](data/handoff-2026-12-03/five/narrow-affine-head-pilot/README.md)

## 已由 Lean 证明

| 部分 | 定理和实际范围 |
| --- | --- |
| 初始范围 | `InitialCertificate.through549756376928` 证明 \(2\le n\le549756376928\) 的两个开半区间均有见证。另已验证到 \(1078000000\) 的素数间隔上界 368。模阶证书还单独验证了 \(70\,000\,000\,018\,143\le n\le70\,000\,000\,018\,144\)。 [初始覆盖](OppermannP2/InitialLastWindowExtension.lean) · [模阶证书](OppermannP2/InitialCertificate/PrimeOrderPilot.lean) |
| 初段 Greaves 接合 | 16 行覆盖 \(2^{39}-1\le n\le2^{55}-1\)，最小整数余量为 `6523259212`。加权切比雪夫积分和定向端点给出所需的倒数和界 `223687/2000000000`，严格小于筛表的 `400000/1518^3`。Lean 无条件证明连续初段 \(2\le n\le2^{55}-1\)。 [解析估计](OppermannP2/Analytic/SchoenfeldGreavesNoPsi.lean) · [连续覆盖](OppermannP2/Analytic/InitialVerified.lean) |
| 后续 Greaves 精确素数块 | 将同一个已证明的倒数和前缀界接到另外 36 行的内核重放。得到连续定理 \(2\le n\le2^{91}-1\)，没有外部素数估计前提。 [连续定理](OppermannP2/Analytic/GreavesSharedNoPsi.lean) |
| 有限 Greaves 全段 | 全部 51 行已消去外部估计前提。第 37 行只需已证明的倒数和前缀界，第 38–51 行最后一个解析素数块由 Lean 核验的倒数素数和位图给出。连续定理覆盖 \(2\le n\le2^{102}-1\)，只依赖三个标准公理。 [最后的素数块](OppermannP2/Analytic/SchoenfeldGreavesMixedVerified.lean) · [连续定理](OppermannP2/Analytic/GreavesInitialVerified.lean) |
| 有限联合筛 | Lean 核验 \(13000\le128\log_2(n+1)\le26108\) 的筛表。接合定理在三个有限高度的 \(\psi\) 界下把初段延至 \((n+1)^{128}\le2^{26108}\) 的闭端点。分数 24512 后新增的 68 行最小余量为 `715216`。 [联合筛接合](OppermannP2/HalfJointImplicitBandThrough26108.lean) · [连续覆盖](OppermannP2/Analytic/HighD9Assembly.lean) |
| 无外部估计的初段联合筛 | \(2^{29}\) 和 \(2^{30}\) 的切比雪夫端点给出 52 组共用误差，适用于早段 133 行。分数 26416 之后的 42 行复用 196,980 个参考报价，最小整数余量为 1,395,632。中心化减项再核验四行，最小余量为 80,553。接入五列第 38 至 441 行后连续覆盖 \(n\ge2\) 且 \((n+1)^{128}\le2^{29504}\)。 [早段共用估计](OppermannP2/Analytic/SchoenfeldGreavesAnchorBlocks.lean) · [连续初段定理](OppermannP2/Analytic/SchoenfeldJointFiveNarrowExtension.lean) |
| 五列终端筛 | Lean 从模 2310 的半区间轮表重放到分数 1664，核验筛去全部小于 8192 的素数后的两条带符号硬筛列。重复素因子扣除及逐行见证判据已核验。442 行的定向倒数扣除与实际硬筛读数比较给出 `35298215` 的候选最小余量。Lean 已将实际标记状态及观察接合到第 2428 阶段，可供 442 行复用。第 38 行已另核全部报价、费用及两侧见证。覆盖 \(2^{26592}\le(n+1)^{128}\le2^{26608}\)。第 39 至 42 行共用中段、尾部及已核压缩限额，覆盖 \(2^{26608}\le(n+1)^{128}\le2^{26672}\)。各段只依赖三个标准公理。 [四行接合](OppermannP2/Analytic/SchoenfeldJointFiveFourExtension.lean) · [实际接合审计](data/handoff-2026-12-03/audits/FiveObservedRow38.log) · [实际硬筛](OppermannP2/HalfTerminalFiveHard.lean) · [重复因子](OppermannP2/HalfTerminalFiveSquare.lean) · [数值比较](OppermannP2/HalfTerminalFiveCenteredWords.lean) |
| 有限段的二次块界 | 实际模 2310 轮筛的 436 个硬筛组已重放到分数 1600。已核验标记精确递推的正确性、首个真实标记组，以及 89 个压缩候选余量的严格正性。完整定理还需四条标记数值通道的重放。 [硬筛](OppermannP2/HalfTerminalQuadraticHardVerified.lean) · [候选余量](OppermannP2/HalfTerminalQuadraticDebitWords.lean) · [剩余义务](TERM-QUADRATIC.md) |
| \(2^{29}\) 处切比雪夫估计 | Lean 核验全部 44292 个主商块及有限素幂校正，给出 \(|\psi(2^{29})-2^{29}|\le16000\)。由此得到该点的 \(-3\sqrt{x}\le\vartheta(x)-x\le\sqrt{x}\)，以及分数 3648–3776 的前两个混合倒数和估计。 [\(\psi\) 端点](OppermannP2/Analytic/MobiusPsiCut29Verified.lean) · [\(\vartheta\) 端点](OppermannP2/Analytic/SchoenfeldThetaAnchor29.lean) · [混合块](OppermannP2/Analytic/SchoenfeldGreavesAnchorBlocks.lean) |
| \(2^{30}\) 处切比雪夫估计 | 61,440 个普通商块与全部素幂校正已经核验，给出 \(|\psi(2^{30})-2^{30}|\le30000\)。据此得到早段联合筛剩余两块倒数素数和。 [端点定理](OppermannP2/Analytic/MobiusPsiCut30Verified.lean) · [端点审计](data/handoff-2026-12-03/audits/MobiusPsiCut30Verified.log) |
| D1、D2 | 对实际半径 \(r=\lfloor n/2\rfloor\) 验证表址偏移及舍入，证明同余类格点求和与实际余因子质量相等。模 \(2310\) 轮表和从模 \(6\) 依次加入 \(5,7,11\) 的递推分别给出带符号界，每个方向取较小值。 [轮筛初值](OppermannP2/HalfWheelShortcut.lean) · [表址](OppermannP2/HalfWheelAddress.lean) · [轮表](OppermannP2/HalfWheel.lean) |
| D3 | 在实际半区间上证明容斥和固定点向上舍入的逐块递推。接入 \(2^{22}\) 以下的素数表以及由显式 \(\vartheta\) 界推出的宽块质量，得到从轮筛初值到任意四分之一位截止的递推正确性，并用 Lean 内核重放到素数截止 32 的小型检查点。将多个表值打包后，已证明每个有效表位与逐项递推的结果相等。第一个分数差单元（四倍二进制高度 1956）的表已由内核重放，粗筛下界分子为 `8788309542489`。 [块更新](OppermannP2/HalfBlock.lean) · [表递推](OppermannP2/HalfTableWide.lean) · [小型检查点](OppermannP2/HalfTableSmall.lean) · [打包递推](OppermannP2/HalfTablePacked.lean) · [首表复核](OppermannP2/HalfTableFirstD9.lean) |
| D4 | 由 Dusart 的 \(\vartheta\) 四次对数误差推出四分之一位和十六分之一位的倒数和界、标记权上界及整数定向舍入。 [细分定理](OppermannP2/Analytic/PrimeMass.lean) |
| D5、D6、D8 | 证明实际半区间三角权的单模数偏差和傅里叶级数、手稿中的 D8 倒数相位界，以及半径归一化后的完整 D6 矩形界。另证明两种 D6 展开方向的 \(18/25\) 占用折扣和低位几何和的 \(7/2\) 上界。 [D6 矩形](OppermannP2/Analytic/HalfTentRectangle.lean) · [倒数相位](OppermannP2/Analytic/ReciprocalPhase.lean) · [占用折扣](OppermannP2/Analytic/PairOccupancy.lean) |
| D7 | 由 Selberg 筛推出原数值表的两个素数轴系数，覆盖参数 1 至 4096。保留每个平移差的精确重数，结合倒数相位界、加权 Cauchy–Schwarz 和三项傅里叶矩，得到两个半区间实际三角权的完整归一化矩形界。在高度 1837 的素数位 295 上，把经核验的误差字 `16827125` 接到了实际 Rosser 标记筛。该行的误差证明仍使用四次对数切比雪夫界。 [素数轴](OppermannP2/Analytic/BrunLagDyadic.lean) · [矩形](OppermannP2/Analytic/BrunFourier.lean) · [模数位求和](OppermannP2/Analytic/BrunLedger.lean) · [实际 Rosser 筛](OppermannP2/Analytic/BrunMarkedUpstream.lean) |
| D6/D7 共用密度矩 | 已证明按分量衰减的 D6/D7 模数位求和及向上舍入的整数核验。在 H1119 标记位 293 的实际 Rosser 层 1260 上，三个矩合并计费模数位 300–312，组费用上界为 2,529,141，只依赖三个标准公理。整档矩表正在接合。 [通用不等式](OppermannP2/Analytic/D9ComponentMoments.lean) · [实际样本](OppermannP2/Analytic/D9MomentPilot1119.lean) · [三档复算](DYADIC-COARSE.md) |
| D9 下接四格 | \(488\le\log_2(n^2+2n)<489\) 的四格净余量按顺序为 `2664823653`、`3643941866`、`4421332766` 和 `5035003547`。采用同一 D3 表的地址 `8,6,4,2`，分别取 \(Y=951,952,953,954\) 及 \(Z=190\)。每格核验了 171 个解析标记位、614 个解析返还箱和 17 个补充物理返还箱。 [下端](OppermannP2/Analytic/LowerD9Cells/Cell1952.lean) · [上端](OppermannP2/Analytic/AdaptiveD9BelowVerified.lean) |
| D9 紧凑四格 | 独立核验了 \(495.75\le\log_2X<496.75\)，逐格整数余量为 `3158907667`、`1993816233`、`285877769`、`2734854689`。标记扣除、物理表和按箱返还均由 Lean 内核核验。 [第一格](OppermannP2/Analytic/AdaptiveD9CompactCell/Verified.lean) · [第四格](OppermannP2/Analytic/AdaptiveD9CompactCell1986/Verified.lean) |
| D9 首格 | 给定 `Theta4` 和 `ThetaRoot`，Lean 证明 \(489\le\log_2(n^2+2n)<489.25\) 的所有整数 \(n\) 都有两个开半区间见证。192 个标记块、614 个解析素数对返还、17 个补充物理箱和净余量 `16930736` 均已核验。首格也可通过三个有限高度的 \(\psi\) 前提调用。 [首格定理](OppermannP2/Analytic/AdaptiveFirstD9Verified.lean) · [有限高度归约](OppermannP2/Analytic/AdaptiveFirstD9VerifiedRH.lean) |
| D9 第二格 | 给定同样两个切比雪夫界，Lean 连续覆盖 \(489.25\le\log_2(n^2+2n)<489.5\)，整数余量 `1145507157`。已核验 171 个解析标记块、21 个物理块和 631 个返还箱。 [第二格定理](OppermannP2/Analytic/AdaptiveSecondD9Verified.lean) · [证书生成](check_second_d9_weighted_cells.py) |
| D9 第三格 | 给定同样两个切比雪夫界，Lean 连续覆盖 \(489.5\le\log_2(n^2+2n)<489.75\)，整数余量 `173235077`。取 \(Y=957\)，把同一物理表平移四个地址。 [第三格定理](OppermannP2/Analytic/AdaptiveThirdD9Verified.lean) |
| D9 第四格 | 给定同样两个切比雪夫界，Lean 证明 \(489.75\le\log_2(n^2+2n)<490\)，整数余量 `574428834`。新选筛级沿用已核验的宽表。 [第四格定理](OppermannP2/Analytic/AdaptiveFourthD9Verified.lean) · [证书生成](check_d9_repriced_columns.py) |
| D9 第五、六格 | 第五和第六格的整数余量为 `482010370`、`414157171`。给定两个切比雪夫界，两格分别接在第四、第五格之后。 [前六格合并](OppermannP2/Analytic/AdaptiveFirstSixD9.lean) |
| D9 第七、八格 | 整数余量为 `594522984`、`186669337`。给定两个切比雪夫界，前八格合并覆盖 \(489\le\log_2(n^2+2n)<491\)。 [前八格合并](OppermannP2/Analytic/AdaptiveFirstEightD9.lean) |
| D9 第九、十格 | 整数余量为 `1068655444`、`406826181`。两格在局部倒数素数和上用到了 `ThetaRoot`。前十格合并覆盖 \(489\le\log_2(n^2+2n)<491.5\)。 [前十格合并](OppermannP2/Analytic/AdaptiveFirstTenD9.lean) |
| D9 第十一、十二格 | 整数余量为 `187780028`、`219756506`。第十二格的高位素数和界由 Schoenfeld 推出。前十二格合并覆盖 \(489\le\log_2(n^2+2n)<492\)。 [前十二格与有限 \(\psi\) 界的接合](OppermannP2/Analytic/AdaptiveFirstTwelveD9RH.lean) |
| D9 第十三、十四格 | 整数余量为 `49923605`、`614230533`。第十三格使用更紧的半径归一化和逐箱返还。第十四格的两个素数轴同时使用加强后的倒数素数和界。 [第十三格接合](OppermannP2/Analytic/AdaptiveFirstThirteenD9RH.lean) · [第十四格](OppermannP2/Analytic/AdaptiveFourteenthD9Verified.lean) |
| D9 第十五、十六格 | 实际高度重算了 614 个素数对箱的空间余量，整数余量为 `1210778143`、`424706524`。前十六格合并覆盖 \(489\le\log_2(n^2+2n)<493\)。 [前十六格合并](OppermannP2/Analytic/AdaptiveFirstSixteenD9RH.lean) |
| D9 第十七至二十格 | \(493\le\log_2(n^2+2n)<494\) 的整数净余量依次为 `2429894`、`468179379`、`306964266`、`17502290`。物理部分重放了 19 个箱，第十八和十九格按半位和四分位对两条素数轴细分返还，第二十格另核验两个重定价的素数对箱。含下接八格的连续证书覆盖 \(487\le\log_2(n^2+2n)<494\)。 [第二十格](OppermannP2/Analytic/AdaptiveTwentiethD9Verified.lean) · [下接格](OppermannP2/Analytic/LowerD9Cells/Cell1948.lean) · [连续覆盖](OppermannP2/Analytic/HighD9ExtendedRH.lean) |
| D9 上接七格 | \(494\le\log_2(n^2+2n)<495.75\) 的净余量为 `60405857`、`81249413`、`149937774`、`227624193`、`284433650`、`318933952`、`377475904`。前四格使用 Rosser 换层表的 128 层，后三格沿用同一顺序延至 160、192 和 224 层。给定三个有限高度的 \(\psi\) 界，35 格连续覆盖 \(487\le\log_2(n^2+2n)<495.75\)。 [前四格](OppermannP2/Analytic/UpperD9Cells/Retimed1976Through1979.lean) · [第五、六格](OppermannP2/Analytic/UpperD9Cells/Retimed1980Through1981.lean) · [第七格](OppermannP2/Analytic/UpperD9Cells/Cell1982.lean) · [总接合](OppermannP2/Analytic/HighD9ExtendedRH.lean) |
| D9 试验带完整定理 | Lean 在无外部估计前提下证明 \(3592\le\log_2(n^2+2n)<3593\) 的两侧见证。调和和、空间误差、物理表末行和零返还余量 `318311167` 全部由内核核验。沿用两张表的相邻下格也已核验，余量为 `2683875510`。 [试验带](OppermannP2/Analytic/HighD9NoPsiVerified.lean) · [相邻下格](OppermannP2/Analytic/HighD9NoPsiLower.lean) · [转移与重放](DYADIC-3591.md) |
| D9 高位试验带 | 物理余因子表、末行读数、解析标记权和余量均已核验。\(3592\le\log_2(n^2+2n)<3592.25\) 的零返还余量为 `5790049391`。同一证书延至 \(\log_2(n^2+2n)<3593.25\) 时，余量为 `816324532`。相邻下带 \([3591,3592)\) 的零返还余量为 `4425316894`。再下两带 \([3590,3591)\) 和 \([3589,3590)\) 分别将表址移至 160、168，零返还余量为 `311412311`、`1732242704`。给定两个切比雪夫界，Lean 证明两侧见证并将尾段起点降至 \(\lfloor\sqrt{2^{3589}}\rfloor\)。 [最下带实际三角权证书](OppermannP2/Analytic/HighD9Cell3589.lean) [高位定理](OppermannP2/Analytic/HighD9Verified.lean) · [下带与尾段接合](OppermannP2/Analytic/HighD9Extended.lean) · [数值重放](DYADIC-3591.md) |
| 模数密度 | 任意平移区间的无平方因子整数数目上界 \(0.622(b-a)+32\)，以及相应的 \(0.623\) 二进制位密度界。 [密度证明](LegendreP2/DyadicSquarefree.lean) |
| 筛乘积 | 在 Lean 内核中重算 \(2^{22}\) 以下素数的欧拉乘积下界。由 Dusart 的四次对数误差推出半径归一化所需的 \(V(z)\log z>0.56\)，结合 Büthe 的单侧误差推出素数对的乘积密度比。 [显式估计](OppermannP2/Analytic/ExplicitPrimeEstimates.lean) · [初值](OppermannP2/Analytic/VolumeBase.lean) · [乘积界](OppermannP2/Analytic/Volume.lean) |
| 素数估计 | Dusart 的四次对数误差在 \(2\le x<1427\) 已由内核重放全部 1425 个整数单元。用已重建的 Schoenfeld 证明，可由 Mathlib 的黎曼猜想陈述推出 \(x\ge2^{28}\) 的同一误差界。Büthe 的两条 \\(\\vartheta\\) 界已用素数位图和整数定向取整核验到 \\(x=10^7\\)。修正后的 `ThetaRoot` 已归约到三个有限高度的 \\(\\psi\\) 误差界。 [小参数](OppermannP2/Analytic/ExplicitChebyshevSmall.lean) · [Schoenfeld 接合](OppermannP2/Analytic/SchoenfeldUpstream.lean) · [Büthe 直接重放](OppermannP2/Analytic/ExplicitChebyshevButheDirect.lean) · [Büthe 归约](OppermannP2/Analytic/ButheThetaRoot.lean) |
| 四次对数切比雪夫界 | Lean 核验了 \([10000019,2^{28}]\) 的全部 9847 个分块，并与已核验的小参数及 Schoenfeld 大参数证明接合。得到对所有 \(x\ge2\) 的 `Theta4`，依赖仅为三个标准公理。 [全部分块](OppermannP2/Analytic/CompactThetaCertificate/Complete.lean) · [全局定理](OppermannP2/Analytic/CompactThetaVerified.lean) · [重放脚本](scripts/verify_compact_theta.py) |
| A6、A8、A10 | 内核从 `1792.bin` 重算六行的最小余量分子 `1704298485467`，核验实际 1024 箱的标记权和定向取整，并检查原 A10 表全部 240 个子段。在 \(1788\le c\le2156\) 内，实际归一化主项大于 `0.0063`，后续子段使用 `0.00034`。A6 偏差以两侧的实际端点计算。给定 `Theta4` 和修正后的 `ThetaRoot`，Lean 证明 \(4952\cdot10^{537}\le n<4\cdot10^{1932}\) 的两个半区间都有见证。 [归档复核](OppermannP2/Analytic/TailEarlyArchive.lean) · [完整 A10 主项](OppermannP2/Analytic/TailA10All.lean) · [有限尾段](OppermannP2/Analytic/TailA10Verified.lean) |
| 大参数矩形与常数 | 用经过证明的 Fejér 估计得到有限大参数段在 \(\log X\ge2490\) 的矩形偏差界，以及无上界段的带小筛模数矩形界。三组数值误差上界 \(0.00598\)、\(0.00001\)、\(0.00011055\) 亦已形式化。尾段的实际端点、平方因子损失和从正筛权到两侧见证的转移已验证。 [尾段模型](OppermannP2/Analytic/TailModel.lean) · [矩形](OppermannP2/Analytic/TailFloor.lean) · [无上界矩形](LegendreP2/FloorFourier.lean) · [数值界](OppermannP2/Analytic/TailEnvelope.lean) |
| 终端 D9 连续段 | \(1494\le\log_2 X<3019\) 的连续 1525 格已无条件核验。降到高度 1825 的档重新选择了 698 个 Rosser 层级。起于 1837 的档校验了 701 个空间扣除字，起始高度总和为 `56944130506`，末格余量为 `1080587035`。 [连续区间定理](OppermannP2/Analytic/D9TerminalCoverage.lean) · [参数化空间定理](OppermannP2/Analytic/D9TerminalSpatial.lean) |
| 高度 901 起的 D9 带 | \(901\le\log_2 X<926\) 已无条件核验。13 个普通 Rosser 支撑通道和 330 个标记位给出统一空间扣除 `100566783212`。第一个整格的精确余量为 `71152285335`。 [高度定理](OppermannP2/Analytic/D9CoarseVerified901.lean) · [重放说明](DYADIC-COARSE.md) |
| \(2^{250}\le n<2^{251}\) 的 D9 带 | 8 个四分之一高度格共用一条奇偶弦界，4 组费用端点已核。统一余量为 22,364,381。 [定理](OppermannP2/Analytic/AdaptiveD9CompactBand2000Through2008/Verified.lean) · [公理审计](data/handoff-2026-12-03/audits/CompactD9Band2000Verified.log) |
| 高度 738 起的 D9 带 | \(738\le\log_2X<1075\) 已用紧凑 Rosser 支撑和实际返还表无条件核验。首档 [738,744) 以两个衰减率归并 D6/D7，用截止 282 的共用单位银行作两次返还，严格余量超过 1,069,000,000。高度 [926,1075) 共用 \(Z=374\) 的密度表和物理返还表。 [连续定理](OppermannP2/Analytic/VerifiedCoverage.lean) · [首档复跑](data/d9-dual-quarter282/738/audit.log) · [公理审计](data/handoff-2026-12-03/audits/VerifiedCoverageUnbounded738Compact1983Through2075.log) |
| 较低的 D9 带 | 高度 \(1074\le\log_2 X<1156\) 已无条件核验。相邻档复用已核验的普通 Rosser 支撑通道。新接入的 [1119,1131) 共用一个空间费用上界 88,726,853,377，两段整数余量分别至少为 13,539,208,576 和 8,345,988,050。 [接合定理](OppermannP2/Analytic/VerifiedCoverage.lean) |
| 低位 D9 延伸 | 连续覆盖 \(487\le\log_2 X<500\)，使用三个有限高度的 \(\psi\) 界。末 15 格使用七份自适应证书，最小整数余量为 `604350781`。 [末 15 格](OppermannP2/Analytic/VariableD9Cells/Height1985Through2000.lean) · [总接合](OppermannP2/Analytic/HighD9Assembly.lean) |
| 有限尾段无外部估计 | 重定价并核验了全部 241 个有限尾段，最后的 A8 分数为 6369。高位试验带的相邻下两格使用 96 个素数对箱，整数余量为 `2667631180` 和 `1251259926`。合并后得到 \(\lfloor\sqrt{2^{3589}}\rfloor\le n<4\cdot10^{1932}\) 的两侧见证。 [D9 下两格](OppermannP2/Analytic/HighD9RefundVerified.lean) · [完整有限尾段接合](OppermannP2/Analytic/HighAllFiniteVerified.lean) |
| 有限尾段重定价 | 在 \(4952\cdot10^{537}\le n\le10^{697}\) 上，重定价的 A8、A10 筛表与实际 A6 误差已接合。区间见证仅需第一条 Büthe 界在 \((2^{25},5\cdot10^{10}]\) 上的剩余部分。 [有限尾段定理](OppermannP2/Analytic/TailA10RepricedPrefix2300.lean) · [重放脚本](scripts/check_repriced_a8.py) |
| 无界尾段 | 从实数区间上的有向倒数和证书接至 \(2^{28}\)，再用已形式化的 Schoenfeld 估计接到 BJS 筛的无界分支。与 241 个有限 A8 档和从高度 1074 开始的连续 D9 证书合并后，\(n\ge2^{537}\) 的两侧均有见证。[1156,1168) 共用一个 Rosser 支撑方案与三次端点余量比较。定理只依赖三个 Lean 标准公理。 [无界尾段定理](OppermannP2/Analytic/HighReciprocalVerified.lean) · [整数端点接合](OppermannP2/Analytic/VerifiedCoverage.lean) |

## 尚需证明的输入

| 输入 | 当前边界 |
| --- | --- |
| 有限段接合 | 总接合还需要有限筛在 \(29504\le128\log_2(n+1)\le31296\) 的无条件见证。二次筛的 416 行共用头、尾费用表。Lean 已核评分 1600–1636 的完整四通道简化筛状态和共用报价，共 15,392 个头部报价及 2,890 个相对尾址。统一上浮的费用上界已合入原预算。若有限筛连续核至分数 \(31296\)，另一条已核接合可直接转用从二进制高度 489 开始的 D9。末端评分 [31168,31296] 的 128 行已共用十份经 Lean 核验的头账和一份尾账。归约定理已核 3,237 段共用路由。统一整数余量 1,861,343 可支付 161,414 的报价保护额，实际报价仍以物理证书为输入。 [总接合](OppermannP2/Analytic/VerifiedCoverage.lean) · [报价核验](data/handoff-2026-12-03/audits/QuadraticFourQuotes1600Through1636.log) · [二次筛](TERM-QUADRATIC.md) |
| 联合筛的倒数素数和 | 有向舍入的有限证书已核到 \(2^{28}\)，给出接合所需的四个倒数和界。其上的误差用已形式化的 Schoenfeld 估计及分部求和处理。两个端点共同给出切点所需的误差 `1/12001`。 [已核接合](OppermannP2/Analytic/HighReciprocalVerified.lean) · [解析推导](OppermannP2/Analytic/SchoenfeldJointAnchored.lean) |
| Büthe 的有限高度 \(\vartheta\) 界 | \(x-\vartheta(x)\le1.95\sqrt{x}\) 的实数端点改为 1427。旧端点的反例 \(x=1426.9\) 已由 Lean 核验。筛表需要此界的素数块以 \(2^{22}\) 或更大的值为下端。到 \\(10^7\\) 的直接计算已完成，余下的是三个 \\(\\psi\\) 误差输入。 [原文定理 2](https://arxiv.org/abs/1511.02032) · [从 1427 起的表述](https://math.dartmouth.edu/~carlp/smoothfinal.pdf#page=6) · [Lean 反例](OppermannP2/Analytic/ExplicitChebyshevButhe.lean) · [Lean 接合](OppermannP2/Analytic/ButheThetaRoot.lean) |
| D7 的表值接合 | Selberg 筛和权函数证明已验证。一轮外部数值试算用这些系数在四倍二进制高度的三段 `[1956,1972)`、`[1972,1982)`、`[1982,2210)` 得到的最小 D9 余量分子分别为 `5023719377`、`1886583168`、`1369765381`。还需将已证明的 D7 界按档案中的矩形划分求和，并完成 D9 全表的内核重放。 [试算复现](OppermannP2/Analytic/BrunSelberg/README.md) |
| D9 接合 | `verified_d9_from489` 无条件覆盖 \(\log_2 X\ge489\)。中段五个标记带共用两组返还弦，最紧严格整数余量为 **434,177,896**。截止 216–248 的标记筛沿用截止 215 的 16 路已核状态，先接到 240，再用同一引理接到 248。解析端点界仅取相对调和误差和定向矩形价格，因此同一组引理也适用于这些新增截止。 [总接合](OppermannP2/Analytic/D9ContinuousCoverage.lean) · [当前归约审计](data/handoff-2026-12-03/audits/VerifiedCoverageStreamedUnbounded489.log) · [标记续算审计](data/handoff-2026-12-03/audits/CompactD9ExtendedMarkerCutoffs.log) |
| 全域归约 | `target_of_rebate800_replay_caps` 以已证有效的物理递推读数为输入，归约到头部报价比较、按绝对地址共用的尾部 45,278 组比较及唯一待证 D9 区间。544 行的费用预算已经合入平方扣除和每笔 667 的保护额，最小整数余量 1,218,699。 [归约定理](OppermannP2/Analytic/FinalEnvelopeReduction.lean) · [公理审计](data/handoff-2026-12-03/audits/Rebate800SharedFeeEnvelopes.log) |
| 简化筛归约 | `target_of_ordinary_two_replay_caps` 使用已证有效的普通硬筛和二阶标记递推。已有头尾预算容许每笔加 25,000，两种行宽使用 2,456 段共用尾址。全部硬筛阶段已通过，实际报价已接合前九档 4,896 笔头部行请求和 2,878 个共用尾址。剩余实际头尾报价与 D9 最后一个接缝为定理输入。 [归约](OppermannP2/Analytic/FinalBufferedEnvelopeReduction.lean) · [内核审计](data/handoff-2026-12-03/audits/Rebate800OrdinaryReplayAndReduction.log) · [实读审计](data/handoff-2026-12-03/audits/Rebate800OrdinaryInitialPilot.log) |
| 实际阶段接合 | 头部全部 6,593 个评分的行段覆盖算术已经通过。包含实际头尾读数的证书已连续接合阶段 0–134，对应 73,440 笔头部行报价及 3,256 个尾部绝对地址。较大阶段组合可先独立核验条件块，再用同一出口打包字接到下一块的入口。 [连续阶段](OppermannP2/FiniteTerminalHead/VerifiedPrefix.lean) · [条件块](OppermannP2/HalfTerminalQuadraticRebate800StageCoverage.lean) · [全域剩余条件](OppermannP2/Analytic/FinalStreamedReduction.lean) |
| D8 共用退款矩 | 各侧片的分母均为 4，一个盒只需预核基准退款、各侧片质量之和及侧片数量。Lean 证明这三个整数给出任意高度的定向退款。18 个实际解析形状的四端点试验，旧核验共 9.58 秒，含预核共用量的新核验共 7.58 秒。 [通用引理](OppermannP2/Analytic/AdaptiveD9BandRefundMoments.lean) · [实际样本](data/compact-d9/bands/2251-2260/RefundMomentsPilot.lean) · [审计](data/handoff-2026-12-03/audits/CompactD9RefundMomentsPilot.log) |

在第一个分数差单元 \((a,Z,Y,J)=(1956,190,955,1957)\)，独立数值复算给出初始权下界分子 `8355795879140`、平方扣除 `8`。只用物理表时，标记扣除是 `9266343072092`，素数对返还是 `254767291898`，余量为 `-655779901062`。加入解析标记上界后，标记扣除降至 `8682207443867`，余量为 `-71644272837`。解析素数对表再增加 `75720780476` 的返还，得到归档余量 `4076507639`。全归档增量的数值复算见原档。Lean 的首格证书所用的箱和定点余量见下文。 [分数差证书](DYADIC-DEFICIT.md) · [物理表计算](check_dyadic_fine.py)

## 源码与复核

根目录中的 `LegendreP2/` 和轮表数据取自勒让德工程冻结提交 `9de9031085733f7060e4102fda4c7d198b4df8f8`。Selberg 筛的权重及分母证明来自 PNT+ 的固定提交，版本及许可见 [Selberg 源码说明](OppermannP2/Analytic/BrunSelberg/README.md)。奥珀曼的 `HalfBlock`、逐点筛权与质量分解、傅里叶部分在相应文件中说明了由哪些勒让德模块改写。初始段复用了勒让德的低素数窗口和 \(2^{22}\) 以下的素数表，并新增了奥珀曼半区间需要的素数窗口。[证书的生成器和数据说明](initial-data/README.md)

在工程目录运行 `lake build`。首个 D3 实际单元和其标记样本单独用 `lake build OppermannP2.HalfTableFirstD9Mark` 重放。以下命令检查默认构建中代表性声明的传递公理。

~~~sh
lake env lean --stdin <<'LEAN'
import OppermannP2
#print axioms OppermannP2.InitialCertificate.through549755813888
#print axioms OppermannP2.InitialCertificate.bandNear7e13
#print axioms OppermannP2.ExplicitPrimeEstimates.quarter_reciprocal_upper
#print axioms OppermannP2.halfWheelSeed_actual
#print axioms OppermannP2.HalfBlock.d3_candidate
#print axioms OppermannP2.HalfTable.replay_sound
#print axioms OppermannP2.HalfTable.Packed.replay_sound
#print axioms OppermannP2.HalfTable.cofactor_enclosure
#print axioms OppermannP2.HalfTable.sampleReplay_checked
#print axioms OppermannP2.HalfTable.marked_block_sound
#print axioms OppermannP2.FineD9.markedWords_sound
#print axioms OppermannP2.FineD9.markedBitMin_sound
#print axioms OppermannP2.FineD9.physicalTiles_sound
#print axioms OppermannP2.FineD9.quarterBitWord_sound
#print axioms OppermannP2.FineD9.pairBoxMax_sound
#print axioms OppermannP2.FineD9.holdsAt_of_margin
#print axioms OppermannP2.FineD9.holdsAt_of_ledger_margin
#print axioms OppermannP2.DeficitSupport.primeWeight_eq_power
#print axioms OppermannP2.DeficitSupport.density_le_profile
#print axioms OppermannP2.AdaptiveSupport.evaluate_update_sound
#print axioms OppermannP2.AdaptiveSupport.chosenUpdate_sound
#print axioms OppermannP2.AdaptiveSupport.weight_update_le
#print axioms OppermannP2.AdaptiveSupport.harmonic_error
#print axioms OppermannP2.AdaptiveSupport.support_score
#print axioms OppermannP2.AdaptiveSupport.deficitWeight_eq
#print axioms OppermannP2.AdaptiveSupport.density_le_row
#print axioms OppermannP2.AdaptiveWords.errorWord_sound
#print axioms OppermannP2.AdaptiveWords.supportWord_sound
#print axioms OppermannP2.AdaptiveWords.densityWord_sound
#print axioms OppermannP2.AdaptiveWindow.weighted_cofactor_error
#print axioms OppermannP2.AdaptiveWindow.refund_lower
#print axioms OppermannP2.AdaptiveFirstMark.cofactor_word
#print axioms OppermannP2.AdaptiveFirstRectangle.mark_debit
#print axioms OppermannP2.ExplicitChebyshevSmall.theta4_small
#print axioms OppermannP2.ExplicitChebyshevButhe.counterexample14269
#print axioms OppermannP2.ExplicitChebyshevTail.theta4_of_psi_sqrt_log_sq
#print axioms OppermannP2.ButheTransfer.theta_large
#print axioms OppermannP2.BrunLag.dyadic_prime_lags_original_factors
#print axioms OppermannP2.BrunDifferencing.weighted_differencing
#print axioms OppermannP2.BrunFourier.halfTent_rectangle_D7_normalized
#print axioms OppermannP2.BrunBudget.terminal1837_prime_rectangle_le
#print axioms OppermannP2.BrunLedger.terminal1837_full_modulus_error_word
#print axioms OppermannP2.BrunMarkedAdapter.marked_row_le_model_add_error
#print axioms OppermannP2.TailEarlyArchive.early_numerator_bound
#print axioms OppermannP2.TailEarlyRows.prime_bin
#print axioms OppermannP2.TailEarlyRows.marked_prime_bin
#print axioms OppermannP2.TailModel.holdsAt_of_normalized_hardWeight
#print axioms OppermannP2.reciprocal_phase_bound
#print axioms OppermannP2.halfTent_rectangle_D6
#print axioms OppermannP2.TailFloor.floor_rectangle
#print axioms OppermannP2.VolumeBase.base
#print axioms OppermannP2.Volume.quarter_product_ratio
#print axioms OppermannP2.SievePointwise.holdsAt_of_halfComponents
LEAN
~~~

公理审计和定理的参数各自需要检查。总接合定理只依赖标准公理，分段覆盖前提仍需要分别证明。

Büthe 的直接计算及其连接证明可用 `lake build OppermannP2.Analytic.ButheThetaRoot` 重放。Lean 核验全部 151 个分块，覆盖 652328 个素数间单元。每个分块从已验证的素数位图取素数，并向下和向上累加定点对数。合并定理 `thetaRoot_of_psi` 只使用三个有限 \\(\\psi\\) 误差输入。 [直接重放](OppermannP2/Analytic/ExplicitChebyshevButheDirect.lean) · [分块生成器](check_buthe_direct.py) · [接合](OppermannP2/Analytic/ButheThetaRoot.lean)

首个有限误差界已直接核验到 \(2^{25}\)，区间从实数 100 开始。后段逐块用核验过的位图数普通素数，再按最小素因子给非素数的素数幂补上定向对数，最后用两个混合端点覆盖整个实数块。最新总接合的首个待证 \(\psi\) 前提从 \(2^{25}\) 之后开始。 [稀疏更新](OppermannP2/Analytic/ButheSparsePsiBlocks.lean) · [完整前缀](OppermannP2/Analytic/SparsePsiCertificate/W65536D6G4/Complete33554432.lean) · [重放脚本](scripts/verify_sparse_psi.py) · [总接合接口](OppermannP2/Analytic/SparsePsiEarly.lean)

三阶显式公式已将 \(x-\psi(x)\) 和 \(\psi(x)-x\) 分别归约到有限的有符号零点和与定向截断尾项。三阶核的主项按 \(|\gamma|^{-4}\) 衰减。 [下侧归约](OppermannP2/Analytic/ButheCubicExplicit.lean) · [上侧归约](OppermannP2/Analytic/ButheCubicUpperExplicit.lean) · [截断预算](OppermannP2/Analytic/ButheCubicKernel.lean) · [连续区间转移](OppermannP2/Analytic/ButheCubicGrid.lean)

共轭后的零点表已核验 \(|\operatorname{Im}\rho|\le10011.107\) 的精确成员关系、20,312 个零点的总数、临界线和单重性。独立的 Euler–Maclaurin 证书核验了正纵坐标在 \(14.13472514173469\) 与 \(14.13472514173470\) 之间的一个零点。 [零点全集](OppermannP2/Analytic/ButheCubicZetaLow.lean) · [窄零点区间](OppermannP2/Analytic/ButheCubicFirstZero.lean)

新增的 200 个正纵坐标带逐点有理区间，最大区间宽度为 \(0.001404\)。以另 21 个区间配合 Gram 点 \(g_{10376}\) 做精确计数，把完备性推进到 \(|\operatorname{Im}\rho|\le10181.405\)，共有 20,712 个零点。 [新带区间](OppermannP2/Analytic/ButheFirstNewZeroBlock.lean) · [精确接合](OppermannP2/Analytic/ButheFirstNewZeroPrefix.lean)

三阶有符号界可先从 Poisson 质量中扣除已核验零点的贡献，再用剩余质量约束截断尾项。截到 \(|\operatorname{Im}\rho|\le10181.405\) 时，\(\beta=1000,2000\) 对应的 Poisson 质量下界分别为 \(2.2741483110,2.3633409082\)，扣除之后的上界分别为 \(0.2631316890,0.5193390918\)。每个零点的纵坐标区间可经临界线复幂及四个分母的扰动界，转成计算有限零点和时的误差预算。 [Poisson 剩余质量](OppermannP2/Analytic/ButheCubicPoisson.lean) · [定向 Poisson 核验](OppermannP2/Analytic/ButhePoissonLow10181.lean) · [下侧零点误差](OppermannP2/Analytic/ButheCubicEnclosure.lean) · [上侧零点误差](OppermannP2/Analytic/ButheCubicUpperEnclosure.lean)

以 \(x=2^{22}\) 为直接计算的衔接点，浮点参数试算在 \((T,\beta,\lambda)=(10011,1000,2997.2)\) 时给出约 \(1.58\) 和 \(1.76\) 的归一化两侧预算。在 \((T,\beta,\lambda)=(40000,2000,8149.2)\) 时对应点的预算约为 \(0.516\) 和 \(0.705\)。这些试算用于选截止高度，后者还需核验零点全集、区间舍入及覆盖单元的全部端点。

高度 \(40000\) 的 Turing 计数锚点已通过核验。Gram 点 \(g_{49421}\) 位于 \((40019.61178,40019.61181)\)。把另一批 24,343 个正纵坐标区间与该锚点接合后，Lean 得到 \(40019.61178\) 以下恰有 49,422 个正纵坐标零点。已核验所有 98,844 个有符号零点的完备性和单重性。使用这些零点推出有限 \(\psi\) 界仍需谱和重放。 [计数锚点](OppermannP2/Analytic/ButheGram40000.lean) · [完整零点证书](OppermannP2/Analytic/ButheZero40000/Complete.lean)

在首个候选实单元 \([2^{22},2^{22}+64]\)，用 \(T=40000\)、\(\beta=2000\)、\(\lambda=8149.2\)。按纵坐标 \(1000\) 与 \(10011.107\) 划分，分别以 \(0.0002,0.0003,0.0008\) 为所需的零点区间半宽。把各复数分母的下界分别保留后，浮点计算给出含零点定位误差与单元宽度的两侧归一化预算约 \(0.58569,0.77613\)。这一单元所需的逐点半宽和定向舍入仍待完整核验。

Lean 已核验 14,723 个新增正纵坐标区间的端点异号，并用 \(g_{25078}\) 的 Turing 锚点证明截止 \(22003.70687\) 处的正纵坐标计数恰为 25,079。证书给出 \(|\operatorname{Im}\rho|\le22003.70687\) 的精确成员关系、全部 50,158 个有符号零点与单重性。 [完整零点证书](OppermannP2/Analytic/ButheZero22003/Complete.lean) · [锚点接合](OppermannP2/Analytic/ButhePrefix40000.lean) · [核验脚本](scripts/check_buthe_zero_prefix_22003.py)

在试验小格 \([4195328,4195392]\)，采用 \(22003.70687\) 为截止及公比 \(33/32\) 的 128 个壳。Lean 已证明下侧和上侧的壳尾误差分别至多 391.2 和 389，并给出主极点的定向界。完成此格的谱和路径还需核验有限下谱和至多 261.7、有限上谱和至少 \(-263.3\)。此格现已由直接筛证书覆盖。 [壳尾界](OppermannP2/Analytic/ButheCubicShell22003.lean) · [端点判据](OppermannP2/Analytic/ButheCubicShellFirstCell.lean) · [参数试算](scripts/scout_buthe_first_cell.py)

为了复用一组频率计算多个采样点，Lean 已证明频率舍入后按泰勒阶分组的公式和频率残差的有向上界。可执行的定点 FFT、由有理泰勒多项式产生的旋转因子，以及从输入区间到全部频率采样的误差传播均已核验。逐零点的有理权可分别向整数坐标取整，并汇总为分箱矩输入。连续覆盖仍需核验实际带权矩和采样表。 [频率分组](OppermannP2/Analytic/ButheTrigGrid.lean) · [分箱整数输入](OppermannP2/Analytic/ButheTrigMomentWords.lean) · [端到端采样界](OppermannP2/Analytic/ButheTrigFFTGrid.lean) · [Büthe 第四节](https://arxiv.org/html/1511.02032#S4)

对全部 400 个满足 \(|\operatorname{Im}\rho|\le397\) 的零点，固定 \(\lambda=8149.2\)。在 \(x=2^{22}\)，下侧加权谱和的实部经定向计算落在 \([-209.0428,-173.0868]\)。在 \(x=2^{22}+64\)，上侧加权谱和的实部落在 \([-215.0382,-179.0822]\)。高度 397 以上的贡献还需另行估计。 [下侧谱和](OppermannP2/Analytic/ButheCubicLow.lean) · [上侧谱和](OppermannP2/Analytic/ButheCubicUpperLow.lean)

有限零点模块使用已有源码重放的 Zeta 提交 `4704234df2d97563936adcaf0b89e2f8955389f9`，以及该工程锁定的 PNT+ 提交 `16a8986210e61636b13d58cec400e8c467441b70`。从 Zeta 的 Lake 环境执行适配器检查，使其 PNT+ 构建目录优先。 [Zeta 冻结源码](https://github.com/smmercuri/zeta/tree/4704234df2d97563936adcaf0b89e2f8955389f9)

~~~sh
export OPPERMANN_LEAN_DIR="$PWD"
(cd "$ZETA_LEAN_DIR" && LEAN_NUM_THREADS=1 lake --no-cache --fail-fast build Zeta.Main \
  Zeta.RiemannVonMangoldt.Main Zeta.ArgZeta.ShiftIdentity \
  PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard)
(cd "$ZETA_LEAN_DIR" && lake env zsh -c '
cd "$OPPERMANN_LEAN_DIR" || exit
export LEAN_PATH="$LEAN_PATH:$PWD/.lake/build/lib/lean:$SCHOENFELD_LEAN_DIR/.lake/build/lib/lean:$PWD/../legendre-p2/lean/.lake/build/lib/lean"
for module in ButheCubicZeroList ButheCubicZetaLow ButheCubicFirstZero ButheCubicEnclosure ButheCubicSamples; do
  lean -j1 -M8192 -o ".lake/build/lib/lean/OppermannP2/Analytic/$module.olean" \
    "OppermannP2/Analytic/$module.lean" || exit $?
done')
~~~

D9 解析素数对返还所需的模数密度已接到自适应筛的加权表。实际标记扣除和返还有共同的带符号主项及矩形偏差。首个标记位的倒数上界 `73855810852` 已由内核核验，给定调和误差字及矩形误差字即可推出该位的实际扣除界。自适应误差表从原始 C++ 导出，Lean 核验了素数分数到 12 的 32 列检查点。 [实际三角权展开](OppermannP2/Analytic/AdaptiveWindow.lean) · [首位扣除](OppermannP2/Analytic/AdaptiveFirstMark.lean) · [32 列检查点](OppermannP2/Analytic/AdaptivePilot.lean)

首个自适应标记列的误差已由内核完整重放。阶数表涵盖两道各 829 列、190 个分数，打包递推以每八个分数为一段，检查两路整数状态并传递逐列不变量。分数 190、层级 828 的上筛误差字为 `2213311173029`，舍入到 \(2^{43}\) 尺度为 `69165974158`。 [阶数核验](OppermannP2/Analytic/AdaptivePackedPlan.lean) · [全宽重放和误差界](OppermannP2/Analytic/AdaptivePackedFirstError.lean) · [重放说明](ADAPTIVE-REPLAY.md)

首个 D9 标记块 \([760,768)\) 已接上 15 个经内核重放的普通末态支撑界。给定 `Theta4` 和 `ThetaRoot`，这一块的扣除分子至多 `74489998447`。代入其余标记位及返还的归档总界后，条件余量分子为 `4056788527`。 [首块证书](OppermannP2/Analytic/AdaptivePackedFirstOrdinaryCell.lean) · [余量接合](OppermannP2/Analytic/AdaptiveFirstLedger.lean)

高度 1956 的 192 个调和价格及 192 个物理价格已由内核重算，全部与归档一致。`total_of_spatial` 接受每位空间误差上界，逐位取解析和物理价格的较小值，并只要求采用解析价格的位提供实际矩形界。素数对返还仍需另证。 [调和价格](OppermannP2/Analytic/AdaptivePackedMarkedHarmonics.lean) · [物理价格](OppermannP2/Analytic/AdaptivePackedMarkedPhysical.lean) · [账本接合](OppermannP2/Analytic/AdaptivePackedMarkedLedger.lean)

同一高度的第二个标记块 \([768,784)\) 已核完 15 个普通支撑界及调和误差，扣除分子至多 `145958387798`。把两个已核标记块接到账本后，余量分子为 `3943034060`，前提是其余标记块以及素数对返还分别达到所列总界。 [第二块证书](OppermannP2/Analytic/AdaptivePackedSecondMark.lean) · [两块接合](OppermannP2/Analytic/AdaptivePackedFirstTwoMarks.lean)

同一单元的物理素数对返还已由内核核验。证书从截止 190 的已核筛表接续到 252，对每个素数位箱取四分位和十六分位返还的较大值，得到分子下界 `254767291898`。在前两块使用已核标记数值且其余标记块达到归档总界的前提下，单用物理返还的整数余量为 `-71777746416`。使余量严格为正至少需要再证明 `71777746417` 的返还增益。 [筛表](OppermannP2/HalfTableFirstD9PairRows.lean) · [物理返还与差额](OppermannP2/Analytic/FirstD9PhysicalRefundCertificate.lean) · [解析返还的舍入与几何接合](OppermannP2/Analytic/AdaptivePairWord.lean)

首格的 614 个解析返还候选已核验下筛调和误差、倒数主项及定向取整。Lean 还验证了把较大素数与筛模数合成乘积轴的恒等式，以及两个相邻乘积位的共同占用界。下一步再使用实际矩形误差和逐箱比较核定返还。 [返还定理](OppermannP2/Analytic/AdaptivePairCandidates.lean) · [乘积轴](OppermannP2/Analytic/AdaptivePairAxis.lean) · [重放命令](ADAPTIVE-REPLAY.md)

首格的标记扣除上界为 8,683,453,614,935，素数对返还下界为 327,674,666,539，净余量为 16,930,736。614 个解析返还所需的 9,210 个末端支撑词、矩形费用及整数定向取整已接到实际三角权。两个开半区间的见证只使用给定的两个切比雪夫界，这两个界可由三个有限高度误差界推出。 [标记扣除](OppermannP2/Analytic/WeightedFirstMarkedSlack3Exact.lean) · [支撑词重放](OppermannP2/Analytic/AdaptivePairSupportChecks.lean) · [返还与余量](OppermannP2/Analytic/AdaptiveFirstD9Reduction.lean) · [首格证书](OppermannP2/Analytic/AdaptiveFirstD9Verified.lean)

A8 接合使用同一工作区的勒让德 `Prefix1792` 完整重放。两个工程采用 Lean v4.35.0 和 mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。内核核对重放终点等于本地 `data/1792.bin` 的两路数据，逐项核对六个 A10 补算行使用的 5954 个表项，并验证实数截断与等级的对应。接合模块覆盖 `1782 ≤ cutoffScore L ≤ 1787`。 [A8 接合](OppermannP2/Analytic/TailA8Upstream.lean)

`earlyActualMain_floor` 核验了普通筛密度、实际等级及 \(e^{31L/250}\le p<e^{125L/263}\) 内各箱标记权的定向取整。修正后的 `ButheA8` 只要求在 \(2^{22}\le x\le10^{19}\) 内有 \(0\le x-\vartheta(x)\le1.95\sqrt{x}\)。块界、跳过空块和对实际筛偏差的控制均从这个前提及 `Theta4` 推导。 [A8 修正](OppermannP2/Analytic/TailA8Sound.lean) · [模型接合](OppermannP2/Analytic/TailA8Upstream.lean)

~~~sh
(cd ../legendre-p2/lean && lake build LegendreP2.ScoredModel.Prefix1792)
lake env zsh -c 'export LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
lean -o .lake/build/lib/lean/OppermannP2/Analytic/TailA8Sound.olean OppermannP2/Analytic/TailA8Sound.lean &&
lean -o .lake/build/lib/lean/OppermannP2/Analytic/TailA8Upstream.olean OppermannP2/Analytic/TailA8Upstream.lean &&
lean OppermannP2/Analytic/TailEarlyActual.lean'
~~~

`TailEarlyReference.connected_band` 给出 \(4952\cdot10^{537}\le n<10^{542}\) 的两个半区间见证，显式使用 `Theta4` 和 `ThetaRoot`。对于其中的 \(n<4954\cdot10^{537}\)，`band_log2` 验证两个实际端点均满足 \(\log_2 X<3592.3\)。这些定理使用硬区间筛。相邻的三角权 D9 试验带也已完成内核重放。 [分段接合](OppermannP2/Analytic/TailEarlyReference.lean) · [三角权证书](DYADIC-3591.md)

~~~sh
(cd ../legendre-p2/lean && lake build LegendreP2.ScoredModel.Prefix1792 \
  LegendreP2.RosserModulusLimit LegendreP2.FullScoreCells LegendreP2.FullScoreBoxes \
  LegendreP2.FullScoreBoxPrice LegendreP2.NestedResidual)
lake env zsh -c 'export LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
for module in TailA8Sound TailA8Upstream TailEarlyActual TailEarlyA6Route \
  TailEarlyA6Pricing TailEarlyA6Boxes TailEarlyA6 TailEarlyReference; do
  lean -j1 -M6144 -o ".lake/build/lib/lean/OppermannP2/Analytic/$module.olean" \
    "OppermannP2/Analytic/$module.lean" || exit $?
done
lean --stdin <<"LEAN"
import OppermannP2.Analytic.TailEarlyReference
#print axioms OppermannP2.TailEarlyReference.connected_band
#print axioms OppermannP2.TailEarlyReference.band_log2
#print axioms OppermannP2.TailEarlyReference.band_margin
LEAN'
~~~

完整 A10 表复用勒让德工程已核验的前缀状态。重放脚本提取归档定理中的数值参数，另行构造并核验奥珀曼所用的证书类型，再逐个接入实际半区间。 [整表重放](check_a10_slabs.py) · [有限尾段](OppermannP2/Analytic/TailA10Verified.lean)

~~~sh
(cd ../legendre-p2/lean && lake build LegendreP2.ScoredSieveConclusion)
lake env python3 check_a10_slabs.py
~~~

把上一步输出的 `A10 output` 绝对路径设为 `A10_REPLAY_DIR`，便可检查有限尾段定理。该路径下的 `oleans/` 由 Lean 构建。

~~~sh
lake env zsh -c 'export LEAN_PATH="$A10_REPLAY_DIR/oleans:$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
lean -j1 -M6144 -o .lake/build/lib/lean/OppermannP2/Analytic/TailA10Actual.olean \
  OppermannP2/Analytic/TailA10Actual.lean &&
lean -j1 -M6144 -o .lake/build/lib/lean/OppermannP2/Analytic/TailA10Verified.olean \
  OppermannP2/Analytic/TailA10Verified.lean &&
lean --stdin <<"LEAN"
import OppermannP2.Analytic.TailA10Verified
#print axioms OppermannP2.TailA10Verified.explicit_band
#print axioms OppermannP2.TailA10Verified.through_height
#print axioms OppermannP2.TailA10Verified.tail_of_unbounded
LEAN'
~~~

`TailVerified.holdsAt_of_theta` 将有限 A10 段与无界 A12、A15 段接合，对每个 `n ≥ 4952*10^537` 给出两个开半区间的见证。无界主项中的素数乘积和分箱倒数和从 `Theta4` 和 `ThetaRoot` 推出，实际倍数计数使用两个端点各自的误差。接合使用共同参考点 `n^2+2*n`，覆盖两个实际端点跨越阈值的情况。 [无界主项](OppermannP2/Analytic/TailNestedMain.lean) · [实际端点误差](OppermannP2/Analytic/TailNestedError.lean) · [完整尾段](OppermannP2/Analytic/TailVerified.lean)

~~~sh
(cd ../legendre-p2/lean && lake build LegendreP2.NestedTailFromDusart)
lake env zsh -c 'export LEAN_PATH="$A10_REPLAY_DIR/oleans:$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
for module in TailNestedDivisors TailNestedError TailNestedWindow TailNestedFinal TailNestedMain TailVerified; do
  lean -j1 -M6144 -o ".lake/build/lib/lean/OppermannP2/Analytic/$module.olean" \
    "OppermannP2/Analytic/$module.lean" || exit $?
done
lean --stdin <<"LEAN"
import OppermannP2.Analytic.TailVerified
#print axioms OppermannP2.TailVerified.holdsAt_of_theta
LEAN'
~~~

高度 1837 的单个标记行也使用同工作区的勒让德 Rosser 筛定理，可独立核验。 [Rosser 接合](OppermannP2/Analytic/BrunMarkedUpstream.lean)

~~~sh
(cd ../legendre-p2/lean && lake build LegendreP2.RosserModulusLimit LegendreP2.ScoredSievePartial LegendreP2.DyadicMarkedExpansion)
lake env zsh -c 'LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH" lean OppermannP2/Analytic/BrunMarkedUpstream.lean'
~~~

Schoenfeld 接合使用 Andrew Sutherland 的源码提交 `0e52d7b1a83fb548f6395546828a923a2e3d9627`。本地已重建并用 `leanchecker` 检查 `SchoenfeldRH.LargeRH`。将 `SCHOENFELD_LEAN_DIR` 设为该工程的绝对路径后，可核验接合。 [源码与独立机器核验](https://math.mit.edu/~drew/shortgrh/#an-arithmetic-consequence-schoenfelds-bound) · [Lean 接合](OppermannP2/Analytic/SchoenfeldUpstream.lean)

~~~sh
(cd "$SCHOENFELD_LEAN_DIR" && lake build +SchoenfeldRH.LargeRH)
lake env zsh -c 'LEAN_PATH="$SCHOENFELD_LEAN_DIR/.lake/build/lib/lean:$LEAN_PATH" lean OppermannP2/Analytic/SchoenfeldUpstream.lean'
~~~

`TailPrimeInputs` 以 Mathlib 的 `RiemannHypothesis` 和 Büthe 的三个有限误差界为输入，推出两个切比雪夫界和整个尾段。最新总接合复用稀疏筛证书，剩余 \(\psi\) 输入分别覆盖 \((2^{25},5\cdot10^{10}]\)、\((5\cdot10^{10},32\cdot10^{12}]\) 和 \((32\cdot10^{12},10^{19}]\)。 [解析前提接合](OppermannP2/Analytic/HighD9ExtendedRH.lean)

若只需 Dusart 四次对数界，Lean 在 \([2^{28},2^{32}]\) 用紧凑区间上的 \(\psi(x)-\vartheta(x)\le2\sqrt{x}\) 将 Schoenfeld 接合起点降至 \(2^{28}\)。结合已有的直接核验，紧凑区间的素数位图现已通过完整重放，从而 `Theta4` 没有任何有限 \(\psi\) 前提。 [较小截止](OppermannP2/Analytic/SchoenfeldCompact.lean) · [直接计算的接合](OppermannP2/Analytic/TailPrimeInputs.lean)

~~~sh
lake build OppermannP2.Analytic.ButheThetaRoot OppermannP2.Analytic.ButheBitmapPsiStage22
(cd ../legendre-p2/lean && lake build LegendreP2.ProofNumeral)
lake env zsh -c 'export LEAN_PATH="$SCHOENFELD_LEAN_DIR/.lake/build/lib/lean:$A10_REPLAY_DIR/oleans:$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
for module in SchoenfeldUpstream SchoenfeldCompact TailPrimeInputs; do
  lean -j1 -M6144 -o ".lake/build/lib/lean/OppermannP2/Analytic/$module.olean" \
    "OppermannP2/Analytic/$module.lean" || exit $?
done'
~~~

紧凑版 `lsernau/grh-lean` 的冻结提交为 `72fead102f663d5c7a407964a13dc0cf9d977207`。已从该源码构建 `Main`，并核验 `riemannHypothesis : RiemannHypothesis` 的公理只包括 `propext`、`Classical.choice` 和 `Quot.sound`。`TailPrimeInputsRH` 将它接入 Schoenfeld 分支，尾段的解析前提只剩用于 `ThetaRoot` 的三段有限高度的 \(\psi\) 界。总接合定理也复用了已核验的前 17 个 Greaves 区间。 [源码提交](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) · [Lean 接合](OppermannP2/Analytic/TailPrimeInputsRH.lean)

```sh
(cd "$GRH_LEAN_DIR" && lake build +Main)
lake env python3 check_greaves_lean.py --through-row 17
lake env zsh -c 'export LEAN_PATH="$GRH_LEAN_DIR/.lake/build/lib/lean:$SCHOENFELD_LEAN_DIR/.lake/build/lib/lean:$A10_REPLAY_DIR/oleans:$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
lean -j1 -M6144 -o .lake/build/lib/lean/OppermannP2/RemainingBands.olean OppermannP2/RemainingBands.lean &&
lean -j1 -M12288 OppermannP2/Analytic/TailPrimeInputsRH.lean'
```

第 18 至 20 行使用共用的 256 列重放，第 21 至 36 行使用共用的 312 列重放。第 37 行使用 316 列，加上宽 8 的费用上界。D9 首格的总接合使用三十七行的合并定理。将 Greaves 和 A10 重放目录分别赋给 GREAVES37_REPLAY_DIR 和 A10_REPLAY_DIR，即可验证总接合。

~~~sh
lake env python3 check_greaves_lean.py --through-row 37
lake env zsh -c 'export LEAN_PATH="$GREAVES37_REPLAY_DIR/oleans:$GRH_LEAN_DIR/.lake/build/lib/lean:$SCHOENFELD_LEAN_DIR/.lake/build/lib/lean:$A10_REPLAY_DIR/oleans:$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
lean -j1 -M12288 OppermannP2/Analytic/AdaptiveFirstD9VerifiedRH.lean'
~~~

初段接合的数值候选由 `python3 generate_greaves_lean_rows.py --initial-bridge` 生成。运行 `lake env python3 check_greaves_lean.py --initial-bridge` 可单独重放 16 行。第 38 行使用 320 列，第 39 至 43 行沿用共享列直至第 340 列，第 44 至 51 行沿用半个二进制高度的共享族直至第 356 列。总接合可在同一构建目录重放初段 16 行和后续 51 行。

~~~sh
lake env python3 check_greaves_lean.py --through-row 51 --with-initial-bridge
~~~

联合筛共用勒让德归档的带符号表。对分数 13640 之后的 25 个行，可由归档重建报价，再逐行运行内核检查。最后一个合并模块导出 `HalfJoint.refined_through_16840`。

~~~sh
replay_dir=$(mktemp -d)
python3 scripts/export_joint_refined_family.py "$replay_dir/rows" --low 13640 --high 16840
lake env python3 scripts/check_joint_refined_family.py "$replay_dir/rows" "$replay_dir/state" --through 16840
~~~

## 有限段与总接合的冷重放来源

用工程 `lean-toolchain` 中的 Lean 4.35.0 和 `lake-manifest.json` 固定的 Mathlib。先从固定上游源码准备依赖，再生成下表的各证书。表中的目录均指复算者自行指定的输出根。合并时将这些根加到 `LEAN_PATH`，使导入名可以直接映射到根下的 `.olean` 文件。只要使用同一套 Lean 和 Mathlib，Python 与 C++ 生成的输入可在不同的绝对路径重新核验。

| 上游导入 | 源码与构建入口 | 加入 `LEAN_PATH` 的目录 |
| --- | --- | --- |
| `LegendreP2.*` | 同一工作区的 `legendre-p2/lean`。在该工程构建所需导入，包括上述 A8/A10、Rosser 模数筛及带符号筛的 Lean 模块。 | `legendre-p2/lean/.lake/build/lib/lean` |
| `SchoenfeldRH.*`、`PrimeNumberTheoremAnd.*` | 上文固定的 Schoenfeld 提交 `0e52d7b1a83fb548f6395546828a923a2e3d9627`，先构建 `SchoenfeldRH.LargeRH`。 | Schoenfeld 工程的 `.lake/build/lib/lean` |
| `Main` | 上文固定的 `lsernau/grh-lean` 提交 `72fead102f663d5c7a407964a13dc0cf9d977207`，在 `grh-compact` 下构建 `+Main`。 | GRH 紧凑工程的 `.lake/build/lib/lean` |
| `A10Certificates.AllRows` | 在 Oppermann 的 Lean 环境中执行 `check_a10_slabs.py`，并先准备其使用的勒让德归档接口。 | 脚本报告的 `A10 output` 下的 `oleans` |

| 工程外生成的导入 | 已保留的输入与生成顺序 | 加入 `LEAN_PATH` 的目录 |
| --- | --- | --- |
| `NoPsiA8Replay.*` | 从 `TailA8NoPsiReplay` 和勒让德的筛表生成调和检查点及无有限 \(\psi\) 前提的 A10 证书。用 `scripts/check_a8_no_psi_prefix.py` 配 `--until 6369 --step 16 --group-size 2 --snapshots-after 1440` 生成 `AllSlabs`。该分组复现接合源码直接导入的全部 `Batch*` 名。以同一输出根运行 `scripts/check_high_marked_no_psi.py` 生成 `HighMarked1440`。 [高位检查点](DYADIC-3591.md) | `NoPsiA8Replay` 的父目录 |
| `HighMarkedChecks.Aggregated` | 用 `check_high_mark_harmonic.py` 从 `data/high-3555-harmonic.tsv` 生成分块与合计。 | 脚本报告的 `Harmonic replay directory` 下的 `oleans` |
| `TerminalSpatialReplay.*` | 原筛阶表从 `legendre-p2-journal/numerical-verification.tar.gz` 解出 `numerical-verification/dyadic/choices`。重新选择筛阶所需的输入保存在 `data/d9-coarse-1200`、`data/d9-coarse-shapes`、`data/d9-coarse-repriced-middle`、`data/d9-coarse-repriced` 及 `data/d9-terminal-seams`。128 个当前源码导入的高度中，41 个来自原补编，87 个来自这些重新定价目录。对每个重新定价目录，将同一目录传给 `choices` 和 `--proposals`，并用 `--first`、`--last` 选择高度。所有批次运行 `scripts/check_terminal_spatial.py` 时使用同一输出根。 | `TerminalSpatialReplay` 的父目录 |
| `CoarseProfileReplay.*` | 从导入名读出宽度、截止与是否使用紧凑系数。用 `scripts/check_d9_coarse_profiles.py` 生成 13 个支撑通道，再用 `scripts/gen_d9_coarse_profile_prefix.py` 生成对应的 `Width…Cutoff…` 或 `CompactWidth…Cutoff…` 模块并交给 Lean。选择相同截止的通道末状态时使用 `--checked-terminal`。 [四分档的串行入口](scripts/replay_d9_quarter282_band.sh) · [紧凑档的串行入口](scripts/replay_d9_cutoff333_band.sh) | `CoarseProfileReplay` 的父目录 |
| `FiveObservedRow38`、`FiveArchiveThrough2428` | 保留的原始输入在 `data/handoff-2026-12-03/five`。如需两阶段磁带，从该目录的 `terminal_checkedmass_layout_four.cpp` 以 C++20 编译，包含勒让德的 `lean/greaves-data`，并定义 `OPPERMANN_FIVE_CHECKPOINT_STRIDE=2`。在包含 `lean-hard.bin`、分组候选表和质量表的工作目录运行。随后用 `scripts/check_five_packed.py` 接至末阶段 2428 并核验末观察，再用 `scripts/gen_five_observed_assembly.py` 接合物理观察及第 38 行。以接合后的阶段 2428 为 `--assembly` 输入，运行 `scripts/gen_five_sparse_limit_agreement.py`，生成 `FiveArchiveThrough2428`。 [物理接合和第 38 行](JOINT-FIVE-SEAM.md) | 各观察检查点及接合输出根 |
| `FiveSharedRows*`、`FiveSharedRange*` | 先准备 `FiveArchiveThrough2428`，再用 `scripts/gen_five_shared_batch.py` 从归档费用、阶段和质量表生成行证书。宽 16 的三批半开范围为 `[43,47)`、`[47,63)`、`[63,87)`，共用从地址 11378 开始的中段，后两批 `--group-size` 分别为 4、6。`[87,146)` 的中段从 13938 开始，每份至多 6 行。较早的宽 4 接合 `[146,150)` 从 9042 开始。完整宽 4 的 `[146,442)` 使用存档的固定命令。 [完整宽 4 重放](data/handoff-2026-12-03/five/narrow-width-four/README.md) | 各行证书的输出根 |
| 共用 D9 标记带 | `[2260,2293)` 与 `[2293,2354)` 各有选定端点、物理母面和 Lean 复验脚本。更低的共享带按其存档的 `summary.json` 继续复验。 [较低共享带](ADAPTIVE-REPLAY.md) · [2260 至 2293](data/compact-d9/compression/2260-2293-z233/README.md) · [2293 至 2354](data/compact-d9/compression/2293-2354-z239/README.md) | 工程 `.lake/build/lib/lean` |

旧接合目录 `VerifiedCoverage` 可单独重建，用于核对历史试验。它包含已被覆盖的局部证书，包括 `HighMarkedChecks` 和五列宽 4 的三份早期短批模块。全域入口使用下方独立的覆盖目录。整套从空缓存的重放尚未在同一进程跑完。

```sh
lake env lean -j1 -M11200 \
  -o .lake/build/lib/lean/OppermannP2/Analytic/VerifiedCoverage.olean \
  OppermannP2/Analytic/VerifiedCoverage.lean
```

### 同名勒让德模块的重放路径

工程自带的 `LegendreP2/` 和兄弟工程有三处可达的同名源码存在差异。

| 模块 | 本工程源码 | 兄弟工程源码 |
| --- | --- | --- |
| `LegendreP2.DyadicSpacing` | 直接导入三个 Mathlib 模块 | 导入 `LegendreP2.ExceptionalAppendix` |
| `LegendreP2.DyadicFullBudget` | 直接导入 Mathlib 的实幂与 tactic | 导入 `LegendreP2.DyadicFullDifference` |
| `LegendreP2.InitialFactorials` | 阶乘证书到 `2^18` | 阶乘证书到 `2^21` |

当前热重放在 `lake env` 设置环境后，把 `legendre-p2/lean/.lake/build/lib/lean` 放在当前工程的构建路径前面。对三条导入单独运行 `lean --deps`，三者都解析到兄弟工程的现存 `.olean`。使用 `lake env` 给出的原顺序时，三者都解析到本工程的 `.olean`。这两次检查都记录产物解析结果。冷构建各模块所需的源码导入分别由上表中的源码规定。 [路径解析审计](data/handoff-2026-12-03/audits/TargetLegendreSearchOrder.log)

### 全域定理的核验

宽行接合从原来的闭合筛回执取得实际状态。`gen_quadratic_wide_stage_receipts.py` 将 78 份旧归档合成 20 个适配批。固定第 134 至 262 阶段及其 56 份回执，两组成对复查的平均耗时从 **29.96 秒**降至 **8.43 秒**。全部 20 批用两个 Lean 进程重编共 110.09 秒。头部 13 批在核验符号位后直接比较打包自然数，同一费用面板的费率只读一次。同进程配对样本的内核耗时从 **5.61 秒**降至 **3.68 秒**，13 批和总定理均已重验。 [阶段和总定理审计](data/handoff-2026-12-03/audits/QuadraticWideBuildPolish.log) · [头部审计](data/handoff-2026-12-03/audits/QuadraticWideHeadKernelSpeed.log)

头部批用 `gen_quadratic_rebate800_wide_head.py` 重生成。`gen_quadratic_checkpoint_fees.py` 和 `gen_quadratic_wide_tail_receipts.py` 重生成费用和尾部核验输入。 [原状态回执的宽行适配](OppermannP2/HalfTerminalQuadraticRebate800WideStages.lean) · [费用和尾址数据](data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/wide-checkpoint128)

各宽行回执批、费用、D9 局部证书和外部解析依赖就绪后，从工程根目录按以下顺序核验总接合。命令继承上表各依赖的 `LEAN_PATH`，并复现上述勒让德产物顺序。

```sh
lake env sh -eu -c '
  export LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH"
  proof_lib=.lake/build/lib/lean/OppermannP2
  for module in FiniteTerminalWide/VerifiedStages \
      HalfTerminalQuadraticRebate800WideHeadQuotes \
      HalfTerminalQuadraticRebate800CheckpointFee \
      Analytic/FinalWideReduction Analytic/VerifiedWide174Target; do
    lean -j1 -M15500 -o "$proof_lib/$module.olean" "OppermannP2/$module.lean"
  done
  lean -j1 -M15500 scripts/audit_quadratic_wide_target.lean
'
```

`wideStages_verified` 连续核验阶段 0 至 2336，给出 `WideCoveredStages 25000 0 2337`。审计脚本检查评分行数、头部评分范围、传递公理以及基线 `oppermann_p2_wide174` 所用的宽行总归约。原有限筛回执的空目录重放已从已核第 38 阶段实跑至第 40 阶段。 [宽行全段审计](data/handoff-2026-12-03/audits/VerifiedTargetWide174.log) · [原筛回执空目录入口](scripts/replay_quadratic_rebate800_marked.py)

用 `lean -j1 -M22500 scripts/audit_quadratic_stock64_target.lean` 核对主定理和有限桥计数定理的传递公理、99 行的相邻端点、主证明的实际依赖，以及主入口加载的环境中无旧评分账表。 [99 行证明审计](scripts/audit_quadratic_stock64_target.lean)

同一 Lean 环境中可用 `lean -j1 -M15500 scripts/audit_verified_target_imports.lean` 重算导入规模并审计最终定理公理。最新空目录样本从已核阶段 38 出发，在移除 A8 证书库的搜索路径后重新生成阶段 39 和 40，所用回执为交由内核验证的闭合等式。 [最新空目录审计](data/handoff-2026-12-03/audits/Rebate800ColdStage40ClosedReceipt.log)
