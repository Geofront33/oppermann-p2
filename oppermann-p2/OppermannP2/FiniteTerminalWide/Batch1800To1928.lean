import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1800To1832
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1832To1864
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1864To1896
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch1896To1928

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1800To1928
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay1800 : WideCertifiedBlock 25000 1800 1802
    Rebate800OrdinaryBoundary1800.packed Rebate800OrdinaryScanReads1800To1802.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1800To1802.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1802 : WideCertifiedBlock 25000 1802 1804
    Rebate800OrdinaryScanReads1800To1802.packed Rebate800OrdinaryScanReads1802To1804.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1802To1804.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1804 : WideCertifiedBlock 25000 1804 1806
    Rebate800OrdinaryScanReads1802To1804.packed Rebate800OrdinaryScanReads1804To1806.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1804To1806.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1806 : WideCertifiedBlock 25000 1806 1808
    Rebate800OrdinaryScanReads1804To1806.packed Rebate800OrdinaryScanReads1806To1808.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1806To1808.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1808 : WideCertifiedBlock 25000 1808 1810
    Rebate800OrdinaryScanReads1806To1808.packed Rebate800OrdinaryScanReads1808To1810.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1808To1810.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1810 : WideCertifiedBlock 25000 1810 1812
    Rebate800OrdinaryScanReads1808To1810.packed Rebate800OrdinaryScanReads1810To1812.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1810To1812.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1812 : WideCertifiedBlock 25000 1812 1814
    Rebate800OrdinaryScanReads1810To1812.packed Rebate800OrdinaryScanReads1812To1814.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1812To1814.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1814 : WideCertifiedBlock 25000 1814 1816
    Rebate800OrdinaryScanReads1812To1814.packed Rebate800OrdinaryScanReads1814To1816.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1814To1816.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1816 : WideCertifiedBlock 25000 1816 1818
    Rebate800OrdinaryScanReads1814To1816.packed Rebate800OrdinaryScanReads1816To1818.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1816To1818.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1818 : WideCertifiedBlock 25000 1818 1820
    Rebate800OrdinaryScanReads1816To1818.packed Rebate800OrdinaryScanReads1818To1820.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1818To1820.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1820 : WideCertifiedBlock 25000 1820 1822
    Rebate800OrdinaryScanReads1818To1820.packed Rebate800OrdinaryScanReads1820To1822.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1820To1822.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1822 : WideCertifiedBlock 25000 1822 1824
    Rebate800OrdinaryScanReads1820To1822.packed Rebate800OrdinaryScanReads1822To1824.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1822To1824.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1824 : WideCertifiedBlock 25000 1824 1826
    Rebate800OrdinaryScanReads1822To1824.packed Rebate800OrdinaryScanReads1824To1826.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1824To1826.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1826 : WideCertifiedBlock 25000 1826 1828
    Rebate800OrdinaryScanReads1824To1826.packed Rebate800OrdinaryScanReads1826To1828.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1826To1828.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1828 : WideCertifiedBlock 25000 1828 1830
    Rebate800OrdinaryScanReads1826To1828.packed Rebate800OrdinaryScanReads1828To1830.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1828To1830.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1830 : WideCertifiedBlock 25000 1830 1832
    Rebate800OrdinaryScanReads1828To1830.packed Rebate800OrdinaryScanReads1830To1832.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1830To1832.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1832 : WideCertifiedBlock 25000 1832 1834
    Rebate800OrdinaryBoundary1832.packed Rebate800OrdinaryScanReads1832To1834.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1832To1834.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1834 : WideCertifiedBlock 25000 1834 1836
    Rebate800OrdinaryScanReads1832To1834.packed Rebate800OrdinaryScanReads1834To1836.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1834To1836.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1836 : WideCertifiedBlock 25000 1836 1838
    Rebate800OrdinaryScanReads1834To1836.packed Rebate800OrdinaryScanReads1836To1838.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1836To1838.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1838 : WideCertifiedBlock 25000 1838 1840
    Rebate800OrdinaryScanReads1836To1838.packed Rebate800OrdinaryScanReads1838To1840.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1838To1840.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1840 : WideCertifiedBlock 25000 1840 1842
    Rebate800OrdinaryScanReads1838To1840.packed Rebate800OrdinaryScanReads1840To1842.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1840To1842.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1842 : WideCertifiedBlock 25000 1842 1844
    Rebate800OrdinaryScanReads1840To1842.packed Rebate800OrdinaryScanReads1842To1844.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1842To1844.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1844 : WideCertifiedBlock 25000 1844 1846
    Rebate800OrdinaryScanReads1842To1844.packed Rebate800OrdinaryScanReads1844To1846.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1844To1846.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1846 : WideCertifiedBlock 25000 1846 1848
    Rebate800OrdinaryScanReads1844To1846.packed Rebate800OrdinaryScanReads1846To1848.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1846To1848.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1848 : WideCertifiedBlock 25000 1848 1850
    Rebate800OrdinaryScanReads1846To1848.packed Rebate800OrdinaryScanReads1848To1850.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1848To1850.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1850 : WideCertifiedBlock 25000 1850 1852
    Rebate800OrdinaryScanReads1848To1850.packed Rebate800OrdinaryScanReads1850To1852.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1850To1852.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1852 : WideCertifiedBlock 25000 1852 1854
    Rebate800OrdinaryScanReads1850To1852.packed Rebate800OrdinaryScanReads1852To1854.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1852To1854.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1854 : WideCertifiedBlock 25000 1854 1856
    Rebate800OrdinaryScanReads1852To1854.packed Rebate800OrdinaryScanReads1854To1856.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1854To1856.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1856 : WideCertifiedBlock 25000 1856 1858
    Rebate800OrdinaryScanReads1854To1856.packed Rebate800OrdinaryScanReads1856To1858.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1856To1858.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1858 : WideCertifiedBlock 25000 1858 1860
    Rebate800OrdinaryScanReads1856To1858.packed Rebate800OrdinaryScanReads1858To1860.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1858To1860.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1860 : WideCertifiedBlock 25000 1860 1862
    Rebate800OrdinaryScanReads1858To1860.packed Rebate800OrdinaryScanReads1860To1862.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1860To1862.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1862 : WideCertifiedBlock 25000 1862 1864
    Rebate800OrdinaryScanReads1860To1862.packed Rebate800OrdinaryScanReads1862To1864.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1862To1864.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1864 : WideCertifiedBlock 25000 1864 1866
    Rebate800OrdinaryBoundary1864.packed Rebate800OrdinaryScanReads1864To1866.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1864To1866.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1866 : WideCertifiedBlock 25000 1866 1868
    Rebate800OrdinaryScanReads1864To1866.packed Rebate800OrdinaryScanReads1866To1868.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1866To1868.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1868 : WideCertifiedBlock 25000 1868 1870
    Rebate800OrdinaryScanReads1866To1868.packed Rebate800OrdinaryScanReads1868To1870.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1868To1870.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1870 : WideCertifiedBlock 25000 1870 1872
    Rebate800OrdinaryScanReads1868To1870.packed Rebate800OrdinaryScanReads1870To1872.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1870To1872.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1872 : WideCertifiedBlock 25000 1872 1874
    Rebate800OrdinaryScanReads1870To1872.packed Rebate800OrdinaryScanReads1872To1874.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1872To1874.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1874 : WideCertifiedBlock 25000 1874 1876
    Rebate800OrdinaryScanReads1872To1874.packed Rebate800OrdinaryScanReads1874To1876.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1874To1876.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1876 : WideCertifiedBlock 25000 1876 1878
    Rebate800OrdinaryScanReads1874To1876.packed Rebate800OrdinaryScanReads1876To1878.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1876To1878.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1878 : WideCertifiedBlock 25000 1878 1880
    Rebate800OrdinaryScanReads1876To1878.packed Rebate800OrdinaryScanReads1878To1880.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1878To1880.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1880 : WideCertifiedBlock 25000 1880 1882
    Rebate800OrdinaryScanReads1878To1880.packed Rebate800OrdinaryScanReads1880To1882.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1880To1882.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1882 : WideCertifiedBlock 25000 1882 1884
    Rebate800OrdinaryScanReads1880To1882.packed Rebate800OrdinaryScanReads1882To1884.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1882To1884.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1884 : WideCertifiedBlock 25000 1884 1886
    Rebate800OrdinaryScanReads1882To1884.packed Rebate800OrdinaryScanReads1884To1886.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1884To1886.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1886 : WideCertifiedBlock 25000 1886 1888
    Rebate800OrdinaryScanReads1884To1886.packed Rebate800OrdinaryScanReads1886To1888.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1886To1888.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1888 : WideCertifiedBlock 25000 1888 1890
    Rebate800OrdinaryScanReads1886To1888.packed Rebate800OrdinaryScanReads1888To1890.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1888To1890.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1890 : WideCertifiedBlock 25000 1890 1892
    Rebate800OrdinaryScanReads1888To1890.packed Rebate800OrdinaryScanReads1890To1892.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1890To1892.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1892 : WideCertifiedBlock 25000 1892 1894
    Rebate800OrdinaryScanReads1890To1892.packed Rebate800OrdinaryScanReads1892To1894.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1892To1894.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1894 : WideCertifiedBlock 25000 1894 1896
    Rebate800OrdinaryScanReads1892To1894.packed Rebate800OrdinaryScanReads1894To1896.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1894To1896.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1896 : WideCertifiedBlock 25000 1896 1898
    Rebate800OrdinaryBoundary1896.packed Rebate800OrdinaryScanReads1896To1898.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1896To1898.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1898 : WideCertifiedBlock 25000 1898 1900
    Rebate800OrdinaryScanReads1896To1898.packed Rebate800OrdinaryScanReads1898To1900.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1898To1900.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1900 : WideCertifiedBlock 25000 1900 1902
    Rebate800OrdinaryScanReads1898To1900.packed Rebate800OrdinaryScanReads1900To1902.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1900To1902.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1902 : WideCertifiedBlock 25000 1902 1904
    Rebate800OrdinaryScanReads1900To1902.packed Rebate800OrdinaryScanReads1902To1904.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1902To1904.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1904 : WideCertifiedBlock 25000 1904 1906
    Rebate800OrdinaryScanReads1902To1904.packed Rebate800OrdinaryScanReads1904To1906.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1904To1906.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1906 : WideCertifiedBlock 25000 1906 1908
    Rebate800OrdinaryScanReads1904To1906.packed Rebate800OrdinaryScanReads1906To1908.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1906To1908.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1908 : WideCertifiedBlock 25000 1908 1910
    Rebate800OrdinaryScanReads1906To1908.packed Rebate800OrdinaryScanReads1908To1910.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1908To1910.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1910 : WideCertifiedBlock 25000 1910 1912
    Rebate800OrdinaryScanReads1908To1910.packed Rebate800OrdinaryScanReads1910To1912.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1910To1912.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1912 : WideCertifiedBlock 25000 1912 1914
    Rebate800OrdinaryScanReads1910To1912.packed Rebate800OrdinaryScanReads1912To1914.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1912To1914.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1914 : WideCertifiedBlock 25000 1914 1916
    Rebate800OrdinaryScanReads1912To1914.packed Rebate800OrdinaryScanReads1914To1916.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1914To1916.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1916 : WideCertifiedBlock 25000 1916 1918
    Rebate800OrdinaryScanReads1914To1916.packed Rebate800OrdinaryScanReads1916To1918.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1916To1918.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1918 : WideCertifiedBlock 25000 1918 1920
    Rebate800OrdinaryScanReads1916To1918.packed Rebate800OrdinaryScanReads1918To1920.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1918To1920.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1920 : WideCertifiedBlock 25000 1920 1922
    Rebate800OrdinaryScanReads1918To1920.packed Rebate800OrdinaryScanReads1920To1922.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1920To1922.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1922 : WideCertifiedBlock 25000 1922 1924
    Rebate800OrdinaryScanReads1920To1922.packed Rebate800OrdinaryScanReads1922To1924.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1922To1924.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1924 : WideCertifiedBlock 25000 1924 1926
    Rebate800OrdinaryScanReads1922To1924.packed Rebate800OrdinaryScanReads1924To1926.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1924To1926.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay1926 : WideCertifiedBlock 25000 1926 1928
    Rebate800OrdinaryScanReads1924To1926.packed Rebate800OrdinaryScanReads1926To1928.packed := by
  apply reuse_full_quadratic_scan Rebate800OrdinaryScanReads1926To1928.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 1800 1928
    Rebate800OrdinaryBoundary1800.packed Rebate800OrdinaryScanReads1926To1928.packed :=
  replay1800 |>.append replay1802 |>.append replay1804 |>.append replay1806 |>.append replay1808 |>.append replay1810 |>.append replay1812 |>.append replay1814 |>.append replay1816 |>.append replay1818 |>.append replay1820 |>.append replay1822 |>.append replay1824 |>.append replay1826 |>.append replay1828 |>.append replay1830 |>.append replay1832 |>.append replay1834 |>.append replay1836 |>.append replay1838 |>.append replay1840 |>.append replay1842 |>.append replay1844 |>.append replay1846 |>.append replay1848 |>.append replay1850 |>.append replay1852 |>.append replay1854 |>.append replay1856 |>.append replay1858 |>.append replay1860 |>.append replay1862 |>.append replay1864 |>.append replay1866 |>.append replay1868 |>.append replay1870 |>.append replay1872 |>.append replay1874 |>.append replay1876 |>.append replay1878 |>.append replay1880 |>.append replay1882 |>.append replay1884 |>.append replay1886 |>.append replay1888 |>.append replay1890 |>.append replay1892 |>.append replay1894 |>.append replay1896 |>.append replay1898 |>.append replay1900 |>.append replay1902 |>.append replay1904 |>.append replay1906 |>.append replay1908 |>.append replay1910 |>.append replay1912 |>.append replay1914 |>.append replay1916 |>.append replay1918 |>.append replay1920 |>.append replay1922 |>.append replay1924 |>.append replay1926

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch1800To1928
