# 第二册的矩形与筛模型证书

从 `legendre-p2/lean` 运行下列命令。前三次 `cmp` 逐字节复验生成程序的输出。首次 Lean 构建会重新读取二进制表并检查全部矩形。若只替换了数据文件，先移走本地缓存的 `.lake/build/lib/lean/LegendreP2/DyadicMarkTraceData.olean`，再执行末行构建命令。

```sh
clang++ -std=c++20 -O3 ../verify_weighted_support.cpp -o /tmp/p2-marks
/tmp/p2-marks --mark-trace dyadic-data/marks-2096-2100.rows \
  /tmp/p2-rectangles.bin /tmp/p2-rectangles.rows /tmp/p2-model.bin
cmp /tmp/p2-rectangles.bin dyadic-data/rectangles-2096-2100.bin
cmp /tmp/p2-rectangles.rows dyadic-data/rectangles-2096-2100.rows
cmp /tmp/p2-model.bin dyadic-data/model-212.bin
lake build LegendreP2.DyadicMarkTrace
```

`marks-2096-2100.rows` 选定四个四分之一高度、每个高度 183 个标记素数区间的筛层和费用预算。原生程序 `/tmp/p2-marks --mark-candidates 524 53 236` 可重新生成该表。矩形表按高度、标记素数区间和模数区间编号递增排列，共 100544 项。

每个二进制矩形占 16 字节，字段均为小端无符号整数：

| 字节 | 字段 |
| --- | --- |
| 0–5 | 支撑密度上界的分子，以 $2^{43}$ 为分母 |
| 6–13 | 选定方法的误差上界分子，以 $2^{43}$ 为分母 |
| 14–15 | $8j+k$，其中 $j$ 是截断长度，$k$ 为方法编号 |

编号 0、1、2、3、4 依次表示直接界、完整模数轴、完整素数轴、截断模数轴、截断素数轴。后两种方法的 $j$ 从 1 起算，其他方法取 0。

矩形摘要表每行依次含高度、素数区间编号、筛层、起始记录号、矩形数、主项分子、权重、归一化因子、原始费用总和、逐次归一后的费用总和、修订总价、原预算。Lean 重新计算五类费用和两个总和，并核验修订总价逐行不超过原预算。

`model-212.bin` 按层级 $j=0,\ldots,1147$ 排列。每个层级含 14 个小端无符号 64 位数。第一个数是以 $2^{48}$ 为分母的正号误差分子。随后 13 个数是间距 3 至 15 的正号支撑密度分子，分母为 $2^{43}$。`Trace.facts` 将主项和各矩形密度关联到这些数的精确读数。`Rosser.Groups.ModelBank.verified` 已检查所有 14 个通道从初值到该终态的 212 次递推。


同一生成程序接受高度和标记块的半开端点。下例复现第二批四行及共享模型。第二批有 100985 个矩形。

```sh
/tmp/p2-marks --mark-candidates 525 53 236 > /tmp/p2-525-levels.rows
/tmp/p2-marks --mark-trace 525 53 236 /tmp/p2-525-levels.rows /tmp/p2-525.bin /tmp/p2-525.rows /tmp/p2-525-model.bin
cmp /tmp/p2-525.bin dyadic-data/rectangles-2100-2104.bin
cmp /tmp/p2-525.rows dyadic-data/rectangles-2100-2104.rows
cmp /tmp/p2-525-model.bin dyadic-data/model-212.bin
/tmp/p2-marks --model-peaks 524 > /tmp/p2-212-peaks.rows
cmp /tmp/p2-212-peaks.rows dyadic-data/rosser-maxima-212.rows
lake build LegendreP2.DyadicEightCertified
```

## 540 行的共用细筛状态

`window3820.rows` 每行依次给出原始区间端点 $a,b$、筛截止评分 $Z$、扣款截止评分 $Y$、基础计数下界分子和最后 21 个素数分组的费用上界分子。归一化的分母是 $2^{43}$。在 `legendre-p2/lean` 下可以重新生成并比对这些数值：

```sh
lake env lean dyadic-data/preview_window.lean > /tmp/p2-shared-window.rows
cmp /tmp/p2-shared-window.rows dyadic-data/window3820.rows
lake build LegendreP2.DyadicWindow3820Rows
```

同一份 7689 格状态从评分 56 演进至 1544，在 212 至 386 的每个实际截止位置保留检查点。第 $a$ 行丢掉低端 $2(3820-a)$ 格，再读取所需的 $4Y+1$ 格。各行仅使用满足 $d^{16}\,2^{2(3820-a)}\le 2^s$ 的物理格子，因此移位后对正整数 $d$ 给出正确计数。Lean 也检查最右端 $4Y$ 满足宽度约束。

若前段矩形已经覆盖该行全部标记，读取的末 21 组仅供单独比对。合计各段时应按两份实际覆盖的端点选用费用。

## 第二册矩形定价的内核复验

`DyadicCompactPacked` 从已读入 Lean 的每个标记组取出矩形。完整方法至多检查三个整数平方上界，截断方法至多检查五个。每个候选都要满足原定点公式的平方不等式，Lean 还检查原始密度、整组费用和标记区间。得到的命题与原有的 `Compact.indexOK` 完全一致。

从 `legendre-p2/lean` 运行以下命令，可以在同一 Lean 进程中比较原程序、逐格中间值证明和按组检查平方上界三种方法。测试固定使用高度 954 的 16 个标记组，合计 906 个矩形。输出每组耗时和最后一个证明的公理依赖。

```sh
lake build LegendreP2.DyadicCompactPacked LegendreP2.DyadicSnapshot385
lake env lean dyadic-data/benchmark_pricing.lean
```

## 双标记退款和延长后的区间

原有 540 行的退款使用 `refund-rectangles.bin`。在每个起点保持筛截止和单标记费用不变，把右端改为整数评分 $J$，会同时改变基础计数权重和各素数对的退款权重。下列命令重算全部候选终点及所选证书。C++20 程序需要 Boost.Multiprecision。如使用 Homebrew 的 Boost，编译时可加入 `-I"$(brew --prefix boost)/include"`。

```sh
lake env lean --run dyadic-data/export_refund_lanes.lean /tmp/refund-lanes.bin
c++ -std=c++20 -O3 dyadic-data/build_refund_anchors.cpp -o /tmp/build-refund-anchors
/tmp/build-refund-anchors /tmp/refund-lanes.bin dyadic-data /tmp/refund-anchors
cmp /tmp/refund-anchors/refund-anchor-frontiers.rows dyadic-data/refund-anchor-frontiers.rows
cmp /tmp/refund-anchors/refund-anchors.rows dyadic-data/refund-anchors.rows
cmp /tmp/refund-anchors/refund-anchors.bin dyadic-data/refund-anchors.bin
```

`refund-anchor-frontiers.rows` 每行依次记录起点、原终点、固定原退款的两个终点估计、重新加权的两个终点估计、原终点退款下界、重加权终点退款下界，以及在该终点计入退款前的净分子。每一对终点分别使用逐次取整总和的下界和上界。540 行的两种估计各自完全相符。这里比较的候选方案只使用同一张细筛母表在 386 及以下截止处的读数。

`refund-anchors.rows` 每行给出起点、原终点、衔接下一段的终点、该方案能到达的最大终点、是否沿用原退款、采用的退款分子、使用的新矩形数、净余量分子和原稿所列原始余量。沿用原退款的 79 行直接应用关于终点的单调性。其余 131 行在二进制文件中共有 211705 个有序矩形。整数分母为 $2^{43}$。所有已选区间首尾衔接到 $[2096,3825)$。几何有效性和金额由 Lean 逐行核验。

## 高度 955 到 1074 的区间

这里的高度 $h$ 表示 $2^h\le n^2+2n<2^{h+1}$。高度 955 到 968 复用高度 955 的矩形，并在两个右端点核算同一组 9485 个双标记退款矩形。高度 968 到 1074 使用 11 个起点，固定素数筛截止评分 386 和已核验的 1932 层模型。起点为 $h$ 时，单标记权重使用 $Y=2h-32$。每个首段的矩形费用写为 $M+2^{-3\delta/32}E$，其中 $\delta$ 为超出起点的四分之一高度评分。$M$ 是该首段调和主项的整数上界，$E$ 是在原始起点对全部所选矩形误差的整数上界。最后 21 个素数分组由 8633 格的三角窗单独支付。 这 106 个整高度区间中，$1027\le\log_2(n^2+2n)<1028$ 的整数净余量最小，分子为 $2783640209$，分母为 $2^{43}$。

11 个二进制文件共含 4222 个素数分组。每个分组先按小端写入 2 字节筛层、2 字节显式矩形个数、8 字节 $M$、8 字节 $E$，随后沿用上表的 16 字节矩形格式。共保留 294491 个显式矩形，另有 847047 个模数分组满足直接界的一单位估计。

~~~sh
c++ -std=c++20 -O3 dyadic-data/build_late_anchor.cpp -o /tmp/p2-late-anchor
for h in 968 978 988 998 1008 1018 1028 1038 1048 1058 1063; do
  y=$((2*h-32))
  /tmp/p2-late-anchor "$h" "$y" "/tmp/p2-late-$h.bin" &&
    cmp "/tmp/p2-late-$h.bin" "dyadic-data/late-$h-$y.bin" || exit 1
done
lake build LegendreP2.DyadicBeyond1074
~~~

程序集给出各分组的候选费用与筛层。Lean 的 `certifyLateAnchor%` 检查每个显式矩形的支撑密度、方法和有向舍入，验证分组费用并连接素数分组的实际加权计数。`LegendreP2.inSquare_from_955_to_1074` 的四个解析输入为 `DyadicPrimeMass.Theta4`、`Cutpoints.Dusart56 C`、`DusartReduction.ButheTheta2` 和 `ExceptionalMean.BrunTitchmarsh`。

## 原表末端以上的退款

`DyadicRefundAfter955` 在筛截止 386、权重截止 1871 的规则下，使用第 387 至第 515 组的真实细筛状态。9485 个不相交的矩形给出任意非负整数 $k$ 的退款分子下界 $155686218581+150509083k$，对应的右端评分是 $3824+k$。若同时调整权重截止和右端，`DyadicRefundShift` 可按两者之差及新的归一化分母换算该结论。

`high-refund-anchors.rows` 记录母高度 4292、宽度 8633 的 11 个锚点。列分别是两轴网格步长、二进制起始和终止高度、权重截止 $Y$、基础分子 $B$、末 21 组单标记费用 $T$、初始退款 $F$、每一评分单位的退款增量 $G$、所用矩形数、搜索时的保守最小余量、达到最小余量的高度偏移。这里的初始终点评分取 $4(h+1)$。各锚点的 `LegendreP2.DyadicHigh.Refund<h>` 模块直接从有物理证明的母窗选取矩形，并分别验证 $B,T,F,G$。如需检查其他权重，可把每行一对整数 $h,Y$ 的文本文件作为最后一个参数：

```sh
lake env lean --run dyadic-data/preview_after955.lean /tmp/4292-lower.bin /tmp/4292-base.rows /tmp/heights-and-weights.rows
c++ -O3 -std=c++20 dyadic-data/probe_refund_after955.cpp -o /tmp/probe-refund
/tmp/probe-refund /tmp/4292-lower.bin /tmp/4292-base.rows 8 32
```

更高的 42 个候选区间列在 `high-anchors.rows`，其筛截止随起点变化。母高度为 7200，宽度为 14449，检查点从 386 到 820。每个检查点的二进制数据先排列上误差、再排列下误差，各 14449 个小端 64 位整数。`upper-refund-anchors.rows` 逐行记录起点、终点、筛截止、权重截止、前标记主项、前标记误差、$B,T,F,G$、两轴步长、矩形数、最大次素数分组终点以及净余量下界。这一表的 $F$ 对应起点评分 $4h$，右端 $J$ 处的退款分子至少是 $F+G(J-4h)$。各区间的新退款共使用 384 个矩形。

```sh
lake env lean --run dyadic-data/export_mesh_lanes.lean /tmp/p2-height1800-mother.bin 7200 14449 386 820
python3 dyadic-data/survey_refund_mesh.py /tmp/p2-height1800-mother.bin dyadic-data/high-anchors.rows > /tmp/upper-refund-anchors.rows
cmp /tmp/upper-refund-anchors.rows dyadic-data/upper-refund-anchors.rows
```

## 高度 1074 至 1800

`high-anchors.rows` 每行给出起止二进高度、筛截点 $z$、标记上限 $Y$、主扣款和附加误差的整数分子，后两项的分母为 $2^{43}$。42 行在公共的 3622 层模型上取值。下列命令从 Lean 项目目录运行。

```sh
c++ -std=c++20 -O3 dyadic-data/build_late_anchor.cpp -o /tmp/p2-late-anchor
python3 dyadic-data/check_higher.py --generator /tmp/p2-late-anchor --write-modules
```

单独重验首个高度可加 `--until-height 1085 --recheck`。`upper-refund-anchors.rows` 中的 384 个矩形给出这 42 段所用的实际退款下界。`DyadicWindow7200Trail` 用同一个三角窗覆盖各行的素数截点。

## 全素数评分筛的主项

`scored-sieve-slabs.rows` 的三列是起点评分、终点评分和归一化净主项下界的分子，分母为 $2^{48}$。240 个连续区段覆盖评分 1788 至 6369。`scored-sieve-peaks.rows` 给出 6369 步未裁剪递推的最高字值。每个区段在 `scored-sieve-maxima.bin` 中占 1025 个小端 64 位整数，对应一个基础负号误差和 1024 个标记素数区段的正号误差。可在独立目录重建全部输入。

```sh
c++ -std=c++20 -O3 dyadic-data/build_scored_slabs.cpp -o /tmp/p2-scored-slabs
mkdir -p /tmp/p2-score-verification
/tmp/p2-scored-slabs /tmp/p2-score-verification/peaks.rows /tmp/p2-score-verification/slabs.rows /tmp/p2-score-verification/starts /tmp/p2-score-verification/maxima.bin
cmp /tmp/p2-score-verification/peaks.rows dyadic-data/scored-sieve-peaks.rows
cmp /tmp/p2-score-verification/slabs.rows dyadic-data/scored-sieve-slabs.rows
cmp /tmp/p2-score-verification/maxima.bin dyadic-data/scored-sieve-maxima.bin
diff -qr /tmp/p2-score-verification/starts dyadic-data/scored-starts
```

`ScoredModel.Block*` 从独立起点重放每一步，保留起点假设。`ScoredModel.Prefix*` 验证相邻状态的两个完整整数字相等，并从零状态接通每一段。`ScoredModel.Slabs*` 检查实际终点字在每个闭区间内的最大值及向上取整扣款。`ScoredSieveConclusion` 汇合上述定理。每个数值不等式均由 Lean 内核核验。
