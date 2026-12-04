# 初段素数窗口的证书

这些文件给出有限素数链，覆盖一个全局窗口及十四个局部窗口。原始 15 份证书证明每个满足 `1 ≤ n ≤ 4915200000` 的平方开区间含有素数或两个素数的乘积。同一末窗口的加强证书 `band13-398.cert` 将覆盖延伸至 `n=6323071358`。

第一行是十六进制的逆元。后续每行依次给出分块起点、锚点数，以及一个十六进制整数。按窗口规定的步长提取该整数的各位，从低位到高位依次加一，就得到相邻锚点的正差。全局步长为 256，十四个原始局部窗口的步长为 512，加强证书的步长为 398。全局链从一百万开始，之前的区间沿用 `FiniteCheck.million_window`。

Lean 从这些数据重建每个锚点，证明链覆盖整个窗口，再按平衡树求出实际锚点的积 $P$。取 $k$ 使所有候选锚点的平方根小于或等于 $2^k$，令 $F=(2^k)!$。内核验证 $(F u)\bmod P=1$，其中 $u$ 是文件所给的逆元。若某个锚点合成，其最小素因子会同时整除 $F$ 和 $P$，从而整除 1。最高阶乘为 $(2^{21})!$。分块乘法等式也逐项经内核验证。

在 `lean` 目录运行 `lake build LegendreP2.InitialComplete` 可验证整段。运行 `lake env leanchecker --fresh LegendreP2.InitialComplete` 可从头重放已编译模块及其全部依赖。原始证书共使用 2,356,188 个锚点，全部素性证明均依赖对应窗口的整数计算。原论文另列出了穷尽筛得到的总素数对数以及最大间隙位置。加强证书另含 179,549 个锚点。`Initial.last_gap_attained` 证明 1258318566413 和 1258318566811 都是素数，并为中间的全部 397 个整数证明合成；这同时给出上界 398 的取等例子。运行 `lake build LegendreP2.LastGap` 可复验加强结果。

如需重生成证书，在本目录运行以下命令。GMP 的头文件和库目录须对编译器可见。

```sh
c++ -std=c++17 -O3 generate.cpp -lgmpxx -lgmp -o /tmp/legendre-gap-certificate
/tmp/legendre-gap-certificate global
for j in $(seq 0 13); do /tmp/legendre-gap-certificate "$j"; done
/tmp/legendre-gap-certificate band13-398
```
