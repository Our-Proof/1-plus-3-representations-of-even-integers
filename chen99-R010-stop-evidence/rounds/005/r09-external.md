# 路线 09　高于 4×10¹⁸ 的外部有限计算

2026-11-26 11:04 UTC 开始。结论分三层。Oliveira e Silva、Herzog、Pardi 的论文给出 4×10¹⁸ 的闭端。Parthibanathan 的归档程序报告从此处至 4.003×10¹⁸−2 的两次覆盖，另有一个可核的单点补上闭端。更高的 4.15625×10¹⁸ 见于 GPU 项目报告。项目自行验证的连续前缀与这些外部报告分别记账。[2014 年原论文](https://doi.org/10.1090/S0025-5718-2013-02787-1)

## 外部归档、端点与成本

Santhiagu Antony Raj Parthibanathan 的仓库 CITATION.cff 将 10.5281/zenodo.19884541 标为 2026 年 4 月的方法预印本，将 10.5281/zenodo.23082138 标为 Zenodo **版本 2** 验证数据。软件的 6.2.0 版本号另计。现行 data/README.md 列出七个档案，逐包列明原始运行或后续复算；本次可取 GitHub 的清单与源码，Zenodo 本体和 DataCite 接口未返回可读档案，未将七包逐一下载验哈希。本文只按作者现行运行表描述全域双跑；不推断这七包在 v2 首发日已全部存在。[作者引文元数据](https://github.com/psaraj12/goldbach-engine/blob/main/CITATION.cff)；[数据目录](https://github.com/psaraj12/goldbach-engine/blob/main/data/README.md)；[档案 DOI](https://doi.org/10.5281/zenodo.23082138)

以 E=4,003,000,000,000,000,000。RESULTS 的表列出三个半开区间 [4.000,4.001)、[4.001,4.002)、[4.002,4.003)，单位 10¹⁸。分界处后一次运行恰从上一末偶数加2开始；实际总数为 1,500,000,000,000,000 个偶数，含 4×10¹⁸ 和 E−2。v5 连扫全部三段，v6/v6.2 按不同段重扫。属于同一作者团队、共用数学方法和部分代码的两条程序路径。早期 v4 首段最后部分的源码溯源有缺，该段另有两次覆盖。作者的 120 万条样例经过 SymPy 素性筛验，重叠运行的 30 万组冷缓存样例一致。120 万包含来自多个运行的记录，同一目标可以重复；绝大多数 N 只有聚合计数。[逐运行端点、时长及样本](https://github.com/psaraj12/goldbach-engine/blob/main/docs/RESULTS.md)；[溯源及例外情形](https://github.com/psaraj12/goldbach-engine/blob/main/docs/PROVENANCE.md)

作者表内 v6/v6.2 四次运行的墙钟总计 2.39+2.28+7.25+3.36=15.28 小时，均使用 AMD EPYC 9J14 的 24 OCPU，折约 366.72 OCPU·时。另一路 v5 要 16.5+17.2 小时（12 OCPU）以及 25.5 小时（24 OCPU），合计 59.2 小时，约 1,016.4 OCPU·时。两路合计 1,383.12 OCPU·时，未计早期 v4 和样例复核。按最快一段的 41,373 M 个偶数/秒外推，单遍约 10.1 小时，仅为同类硬件的理想速度估计。对全范围另外实现一个验证器的墙钟尚无本机实测。[作者实测](https://github.com/psaraj12/goldbach-engine/blob/main/docs/RESULTS.md)

## 假阳性与独立复算的边界

从 GitHub 提取运行 5、6 的确切源文件，在本机按原字节作 SHA-256，分别得到 11525e8d03ba285d9541516399dc0ddd3732b8977b5087b4d7a4ca26c06d10d2 与 b23c765a1ac9232d7253b005eedc018b001d1a2e6f77d383236c5ca6bcc8fb0a，两者均匹配来源清单。小素数表用 Eratosthenes 生成。v6.2 的第 318–379 行用 128 位中间量作大素数七基 Miller–Rabin。全域普通路径的大候选 q≥4×10¹⁸−4×10⁷，故该代码的跳过 a≥q 分支在此无影响。源码第1693–1754行显示，小因子预筛通过之后，仍须 q 已在已验证缓存或通过大素性判据才入账。确定性依赖七基集合在 64 位范围的完备性。独核可使用全分解 Lucas/Pocklington，或者在可承受的分块内使用独立筛或采用另有文献保证的基集。[运行 5 源码](https://github.com/psaraj12/goldbach-engine/blob/main/src/archive/goldbach_v6_2_11525e8d.cpp#L318)；[运行 6 源码](https://github.com/psaraj12/goldbach-engine/blob/main/src/goldbach_v5_batch.cpp)；[数据哈希](https://github.com/psaraj12/goldbach-engine/blob/main/docs/provenance/DATA_SHA256SUMS.txt)

批处理的正确性要求每一置位 i 对应真正的奇素数 N₀+2i−q。源码从奇数位图的 (N₀−q−1)/2 开始读取，末批截去范围外的位；AVX 缓存交替使用相邻机器字。错一位、沿用失效的缓存字、漏掉一个数块，都可能让报告的零遗漏对某个 N 失去逻辑含义。第1687–1692行在完整掩码时一批全数入账，常规模式不输出每个置位的 q。第1464行在 DUMP_ALL 下走标量前缀，第1687行还编译掉整批快跳。因此调试全见证在小窗成功，其覆盖路径和实际 AVX-512 快跳有所区别。生产编译的 SIMD_CHECK 提供逐批标量交叉检查，仍需证实那一检查覆盖了哪些运行。这里没有发现实证假阳性。这些是需要复验的接口。[位片与缓存分支](https://github.com/psaraj12/goldbach-engine/blob/main/src/archive/goldbach_v6_2_11525e8d.cpp#L1430)

复算的三种工作量可由输入直接看清。核实 SHA 检查文件完整性。核查保存的样例可逐行验证 p+q=N 和两加数素性。确认全部目标则须独立重新生成每个 N 的覆盖，或获取足以恢复每个位的证书。可扩展的证书格式是每块记录所有被引入的有证大素数 q、小素数表范围、确切左边和偶数数目；核验器重建小素数位图，逐锚移位作并集，检查缺失位为零。每个 q 只需证明一次。同样硬件和参数下，按作者 99.999132% 热命中率乘以 1.5×10¹⁵，约有 1.30×10¹⁰ 次冷查询成功，仅将这些 q 各存 8 字节已约 104 GB；这是按命中率的估量，实际的新锚数、重复压缩及素性证书都需另计。逐目标各存 8 字节则为 12 PB。作者的公开采样档案没有该全锚列表。本机没有 C++ 编译器，未宣称重跑作者的二进制。[作者逐目标采样说明](https://github.com/psaraj12/goldbach-engine#why-the-result-is-a-proof-for-the-range)

## 本项目的独立边缘复验

另行寻找了 10 个大素数，采用 95 节点全分解 Lucas 原根证书。小加数用试除复验，验证 [E−512,E] 的 257 个偶数全部为两素数之和，含 256 个外部报告内目标和此前表格外的 E。特别 E=17+4,002,999,999,999,999,983。大素数减一为 2·694081·2883669197111，原根取5。证书生成与验证均无需上述作者的 Q-Hot 代码、Miller–Rabin 64 位基集或其样例。路线10已经另写群论与小素数集合核验，各项一致。复算命令为 `python3 -B rounds/005/r09_external_verify.py`，证书 SHA-256 为 e5f450c0e1871213964a7c3df9f2670be262ee6adf4d6c1749c3ddb4cfe6c046。[证书](r09_external_sample.json)；[验算程序](r09_external_verify.py)

2026-11-26 10:23 UTC 的 B580 公告显示从 4.000000 到 4.156250×10¹⁸，另一端浏览器从 5×10¹⁸ 向下，两端未接合。要重做前一段约须查 7.8125×10¹⁶ 个偶数，若保持公告速率 1.45×10¹¹ 个/秒，单遍约 6.24 天。网页展示 2603 个原生切片、聚合统计及约 1/256 的某些直方图采样。对所有连续切片的精确闭端、每个目标的可重算覆盖以及各切片是否独立双算，本次没有取得完整可检验数据。Llorente-Saguer 的另一篇 GPU 工作在修订版只报告重验至 10¹³，并撤回有两项并发错误的旧版部分结果。[B580 公告](https://goldbach.net01.io/)；[统计说明](https://goldbach.net01.io/paper)；[修订论文](https://arxiv.org/abs/2603.07850v2)
