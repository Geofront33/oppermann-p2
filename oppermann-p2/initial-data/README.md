# 初段的素数窗口证书

`global.cert` 来自勒让德工程提交 `9de9031085733f7060e4102fda4c7d198b4df8f8`，包含 273580 个锚点。`half-0.cert` 至 `half-14.cert` 为两个半区间的新证书，共含 753342 个锚点。每份证书覆盖给定整数窗口 \([a,b)\)。对每个整数 \(t\) 落在窗口内，它提供素数 \(q\) 满足 \(t<q\le t+g\)。

每份文件首行记录按十六进制编码的模逆元。后续各行分别为起点、锚点数和一个按十六进制记录的整数。以窗口的最大间距 \(g\) 为基数，自低位起提取各位并加一，得到相邻锚点的正差。Lean 重建锚点及其积 \(P\)，检查整段覆盖，再检查 \((Fu)\bmod P=1\)。其中 \(u\) 为文件给出的模逆元，\(F=(2^k)!\)，所选 \(k\) 保证 \(2^k\ge\lfloor\sqrt{b+g}\rfloor\)。用于窗口查询的锚点均至多为 \(b+g\)。若其中一个是合数，其小因子会同时整除 \(F\) 和 \(P\)，与模逆元等式矛盾。

在工程根目录运行 `lake build OppermannP2.InitialLastWindowExtension` 核验证书和整数接合。定理 `OppermannP2.InitialCertificate.through549756376928` 覆盖 \(2\le n\le549756376928\)。[接合证明](../OppermannP2/InitialLastWindowExtension.lean)

`frontier-low.cert`、`frontier-p1.cert` 至 `frontier-p6.cert` 逐段扩展低位素数窗口。`frontier-0.cert` 至 `frontier-8.cert` 给出九个连续 \(n\) 带使用的高位窗口，其中 `frontier-0.cert` 仍按阶乘计算逆元。其余高位窗口取 \(F\) 为所有小于 \(2^k\) 的素数的积，窗口满足 \(\lfloor\sqrt{b+g}\rfloor<2^k\)。Lean 根据已验证的素数位图核对这个积。合数锚点必有一个小于 \(2^k\) 的素因子，故同一模逆元检查可验证所有用于查询的锚点。[低位参数](../OppermannP2/InitialCertificate/FrontierLowWindows.lean) · [高位参数和指数](../OppermannP2/InitialCertificate/FrontierUpperWindows.lean) · [素数积验证](../OppermannP2/InitialCertificate/Primorial.lean)

`frontier-9.cert`、`frontier-10.cert` 和 `frontier-11.cert` 继续覆盖到 \(2^{37}\)。后两条窗口取 \(k=23\)，由分段筛验证 \([2^{22},2^{23})\) 内的素数，再与原素数积相乘。`frontier-p7.cert` 至 `frontier-p9.cert` 将低位窗口扩到 350,000,000，最大间隔为 248。[分段筛](../OppermannP2/InitialCertificate/SegmentPrimes.lean) · [分段素数积](../OppermannP2/InitialCertificate/FrontierSegmentProduct.lean) · [高位窗口](../OppermannP2/InitialCertificate/FrontierHigherWindows.lean) · [低位窗口](../OppermannP2/InitialCertificate/FrontierHigherLowWindows.lean)

`frontier-12.cert` 将覆盖推进到 \(2^{38}\)。其素数积包含所有小于 \(3\cdot2^{22}\) 的素数，新增的分段筛覆盖 \([2^{23},3\cdot2^{22})\)。`frontier-p10.cert` 与 `frontier-p11.cert` 将低位窗口扩到 637,000,000，最大间隔为 282。[第三段素数积](../OppermannP2/InitialCertificate/FrontierThirdProduct.lean) · [低位窗口](../OppermannP2/InitialCertificate/FrontierDoubledLowWindows.lean)

`frontier-13.cert` 使用第四段素数积，覆盖到 \(2^{39}\)。新的低位证书 `frontier-p12.cert` 至 `frontier-p14.cert` 将低位窗口扩到 1,078,000,000，间隔上界为 368。此处适当放宽低位间隔，减少低位锚点数，同时扩大需要核验的高位窗口。[分段筛和素数积的通用引理](../OppermannP2/InitialCertificate/PrimeBasis.lean) · [第四段素数积](../OppermannP2/InitialCertificate/FrontierFourthProduct.lean) · [低位窗口](../OppermannP2/InitialCertificate/FrontierWideLowWindows.lean)

可选的生成程序需要 C++17 和 GMP。在本目录编译，依次传入文件名去掉扩展名、窗口下端、上端和最大间距。十五个局部窗口的三个参数列于 [WindowGroup0.lean](../OppermannP2/InitialCertificate/WindowGroup0.lean)、[WindowGroup1.lean](../OppermannP2/InitialCertificate/WindowGroup1.lean) 和 [WindowGroup2.lean](../OppermannP2/InitialCertificate/WindowGroup2.lean)。

~~~sh
c++ -std=c++17 -O3 generate.cpp -lgmpxx -lgmp -o /tmp/oppermann-initial-window
/tmp/oppermann-initial-window half-0 50400672 57629858 224
/tmp/oppermann-initial-window frontier-1 111669150944 111748120288 416 --primorial 19
/tmp/oppermann-initial-window frontier-10 30786325579072 30786443285558 448 --primorial 23
/tmp/oppermann-initial-window frontier-12 118747255801104 118747466313350 432 --primorial-cutoff 12582912
/tmp/oppermann-initial-window frontier-13 280375465084410 280375847952133 510 --primorial 24
~~~

## 高位锚点的模阶证书

运行 `lake build OppermannP2.InitialCertificate.PrimeOrderPilot` 可核验另一种素性证书。对每个锚点 \(q\)，证书给出不同的素数 \(r\) 和相应的剩余类 \(u\)，使 \(u^r\equiv1\pmod q\) 且 \(\gcd(u+q-1,q)=1\)。对任何素因子 \(p\mid q\)，这些条件保证 \(u\) 在模 \(p\) 下恰好有阶 \(r\)，故这些素数 \(r\) 的积整除 \(p-1\)。当该积的平方大于 \(q\) 时，最小素因子判据给出 \(q\) 为素数。

证书中的素数阶可继续用较小的素数阶核验，直到落入已有的 \(2^{22}\) 素数位图。试验窗口为 \([6\cdot10^{16},6\cdot10^{16}+4096)\)，间隔上界为 384。它给出 \(70\,000\,000\,018\,143\le n\le70\,000\,000\,018\,144\) 的半区间证书。这段与连续核验范围 \([2,549756376928]\) 尚未接合。[通用核验器](../OppermannP2/InitialCertificate/PrimeOrderWindows.lean) · [试验证书](../OppermannP2/InitialCertificate/PrimeOrderPilot.lean)
