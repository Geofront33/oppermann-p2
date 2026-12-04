# Greaves 筛的费用见证

这一行对应 `15744 ≤ 128 log₂(n+1) ≤ 15808`，筛去小于 `2^20` 的素数。计算使用周期 6 的三角权起始表、步长 4 的硬筛和宽度 32 的标记包。

从 Lean 项目目录运行以下命令，可生成费用见证的独立副本，再和仓库里的文件逐字节比较。

```sh
clang++ -std=c++17 -O3 greaves-data/first_row.cpp -o /tmp/greaves-first
/tmp/greaves-first --fees /tmp/greaves-first-prices.bin
cmp /tmp/greaves-first-prices.bin greaves-data/first_prices.bin
```

每个格的费用占六个字节，按小端序编码。从评分格 2560 开始共有 13311 格。程序输出的三个整数是初始收益 359030922821、标记扣费 358952109283 和平方因子扣费 16910460。差为 61903078，定点分母为 `2^43`。

Lean 读取二进制文件作为候选输出。`GreavesFirstFees0` 至 `GreavesFirstFees12` 分别把候选格值与从实际硬筛状态开始的逐包运算比较。`GreavesFirstTotals` 将完整价格列分为每组 64 格，重算尾部最大费用与扣费总和。可逐个构建以限制峰值内存。

评分 14464 到 15744 的 20 行共享第一行硬筛表及平移后的软筛参数。每一行按自己的标记范围保存，顺序拼接为 `earlier_prices.bin`。以下命令重新生成并比对这 20 行及评分 15808 到 15872 的一行。

```sh
python3 - <<'PYTHON'
from pathlib import Path
import subprocess
import tempfile
with tempfile.TemporaryDirectory() as d:
    part = Path(d) / "prices.bin"
    combined = bytearray()
    for lo in range(14464, 15744, 64):
        subprocess.run(["/tmp/greaves-first", "--earlier", str(lo), "--fees", part], check=True)
        combined.extend(part.read_bytes())
    assert combined == Path("greaves-data/earlier_prices.bin").read_bytes()
    subprocess.run(["/tmp/greaves-first", "--row", "15808", "15872", "20", "502", "--fees", part], check=True)
    assert part.read_bytes() == Path("greaves-data/prices_15808_15872.bin").read_bytes()
PYTHON
```

第三行使用筛参数 500，覆盖评分 15872 到 15936。13,376 个费用格的扣款合计为 355940311969，平方因子扣款为 16777249，余量为 247106131，定点分母为 `2^43`。以下命令可复原其见证并构建定理。

```sh
/tmp/greaves-first --row 15872 15936 20 500 --fees /tmp/greaves-third-prices.bin
cmp /tmp/greaves-third-prices.bin greaves-data/prices_15872_15936.bin
lake build LegendreP2.GreavesThirdCertified
```

评分 15936 到 17568 的 51 行使用 32 宽区段，筛参数均为 500。各行最小净整数余量为 27904437。以下脚本重建整批 4,347,648 字节的价格文件。

```sh
python3 - <<'PYTHON'
from pathlib import Path
import subprocess
import tempfile

with tempfile.TemporaryDirectory() as directory:
    row_file = Path(directory) / "prices.bin"
    combined = bytearray()
    for start in range(15936, 17568, 32):
        subprocess.run(["/tmp/greaves-first", "--row", str(start), str(start+32),
                        "20", "500", "--fees", row_file], check=True)
        combined.extend(row_file.read_bytes())
    assert combined == Path("greaves-data/prices_15936_17568.bin").read_bytes()
PYTHON
```

`GreavesAdvanceCheck00` 到 `GreavesAdvanceCheck29` 按标记包评分核验各行实际要使用的筛系数、前缀和费用。`GreavesAdvanceTotals0` 到 `GreavesAdvanceTotals6` 从同一价格文件核验各行的总扣款。`GreavesAdvanceCertified` 汇合两类证书。

模 2310 的细筛初态由实际剩余类和半单位角点生成。以下命令重建角点文件；Lean 还逐格核验全部 295679 个半径单元，并用周期残差处理更大半径。

```sh
clang++ -O3 -std=c++17 greaves-data/wheel_corners.cpp -o /tmp/greaves-corners
/tmp/greaves-corners 2310 /tmp/greaves-wheel2310.bin
cmp /tmp/greaves-wheel2310.bin greaves-data/wheel2310.bin
lake build LegendreP2.GreavesFullWheelSeed
```

`certified_wheel.hpp` 给出相同的向外取整公式。它读取上述角点文件。
