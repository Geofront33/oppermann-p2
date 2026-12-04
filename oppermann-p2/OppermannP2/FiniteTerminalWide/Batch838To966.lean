import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch838To870
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch870To902
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch902To934
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch934To966

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch838To966
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay838 : WideCertifiedBlock 25000 838 840
    Rebate800OrdinaryBoundary838.packed Rebate800OrdinaryScanReads838To840.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads838To840.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay840 : WideCertifiedBlock 25000 840 842
    Rebate800OrdinaryScanReads838To840.packed Rebate800OrdinaryScanReads840To842.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads840To842.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay842 : WideCertifiedBlock 25000 842 844
    Rebate800OrdinaryScanReads840To842.packed Rebate800OrdinaryScanReads842To844.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads842To844.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay844 : WideCertifiedBlock 25000 844 846
    Rebate800OrdinaryScanReads842To844.packed Rebate800OrdinaryScanReads844To846.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads844To846.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay846 : WideCertifiedBlock 25000 846 848
    Rebate800OrdinaryScanReads844To846.packed Rebate800OrdinaryScanReads846To848.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads846To848.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay848 : WideCertifiedBlock 25000 848 850
    Rebate800OrdinaryScanReads846To848.packed Rebate800OrdinaryScanReads848To850.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads848To850.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay850 : WideCertifiedBlock 25000 850 852
    Rebate800OrdinaryScanReads848To850.packed Rebate800OrdinaryScanReads850To852.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads850To852.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay852 : WideCertifiedBlock 25000 852 854
    Rebate800OrdinaryScanReads850To852.packed Rebate800OrdinaryScanReads852To854.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads852To854.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay854 : WideCertifiedBlock 25000 854 856
    Rebate800OrdinaryScanReads852To854.packed Rebate800OrdinaryScanReads854To856.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads854To856.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay856 : WideCertifiedBlock 25000 856 858
    Rebate800OrdinaryScanReads854To856.packed Rebate800OrdinaryScanReads856To858.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads856To858.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay858 : WideCertifiedBlock 25000 858 860
    Rebate800OrdinaryScanReads856To858.packed Rebate800OrdinaryScanReads858To860.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads858To860.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay860 : WideCertifiedBlock 25000 860 862
    Rebate800OrdinaryScanReads858To860.packed Rebate800OrdinaryScanReads860To862.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads860To862.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay862 : WideCertifiedBlock 25000 862 864
    Rebate800OrdinaryScanReads860To862.packed Rebate800OrdinaryScanReads862To864.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads862To864.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay864 : WideCertifiedBlock 25000 864 866
    Rebate800OrdinaryScanReads862To864.packed Rebate800OrdinaryScanReads864To866.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads864To866.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay866 : WideCertifiedBlock 25000 866 868
    Rebate800OrdinaryScanReads864To866.packed Rebate800OrdinaryScanReads866To868.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads866To868.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay868 : WideCertifiedBlock 25000 868 870
    Rebate800OrdinaryScanReads866To868.packed Rebate800OrdinaryScanReads868To870.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads868To870.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay870 : WideCertifiedBlock 25000 870 872
    Rebate800OrdinaryBoundary870.packed Rebate800OrdinaryScanReads870To872.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads870To872.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay872 : WideCertifiedBlock 25000 872 874
    Rebate800OrdinaryScanReads870To872.packed Rebate800OrdinaryScanReads872To874.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads872To874.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay874 : WideCertifiedBlock 25000 874 876
    Rebate800OrdinaryScanReads872To874.packed Rebate800OrdinaryScanReads874To876.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads874To876.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay876 : WideCertifiedBlock 25000 876 878
    Rebate800OrdinaryScanReads874To876.packed Rebate800OrdinaryScanReads876To878.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads876To878.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay878 : WideCertifiedBlock 25000 878 880
    Rebate800OrdinaryScanReads876To878.packed Rebate800OrdinaryScanReads878To880.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads878To880.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay880 : WideCertifiedBlock 25000 880 882
    Rebate800OrdinaryScanReads878To880.packed Rebate800OrdinaryScanReads880To882.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads880To882.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay882 : WideCertifiedBlock 25000 882 884
    Rebate800OrdinaryScanReads880To882.packed Rebate800OrdinaryScanReads882To884.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads882To884.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay884 : WideCertifiedBlock 25000 884 886
    Rebate800OrdinaryScanReads882To884.packed Rebate800OrdinaryScanReads884To886.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads884To886.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay886 : WideCertifiedBlock 25000 886 888
    Rebate800OrdinaryScanReads884To886.packed Rebate800OrdinaryScanReads886To888.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads886To888.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay888 : WideCertifiedBlock 25000 888 890
    Rebate800OrdinaryScanReads886To888.packed Rebate800OrdinaryScanReads888To890.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads888To890.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay890 : WideCertifiedBlock 25000 890 892
    Rebate800OrdinaryScanReads888To890.packed Rebate800OrdinaryScanReads890To892.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads890To892.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay892 : WideCertifiedBlock 25000 892 894
    Rebate800OrdinaryScanReads890To892.packed Rebate800OrdinaryScanReads892To894.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads892To894.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay894 : WideCertifiedBlock 25000 894 896
    Rebate800OrdinaryScanReads892To894.packed Rebate800OrdinaryScanReads894To896.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads894To896.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay896 : WideCertifiedBlock 25000 896 898
    Rebate800OrdinaryScanReads894To896.packed Rebate800OrdinaryScanReads896To898.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads896To898.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay898 : WideCertifiedBlock 25000 898 900
    Rebate800OrdinaryScanReads896To898.packed Rebate800OrdinaryScanReads898To900.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads898To900.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay900 : WideCertifiedBlock 25000 900 902
    Rebate800OrdinaryScanReads898To900.packed Rebate800OrdinaryScanReads900To902.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads900To902.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay902 : WideCertifiedBlock 25000 902 904
    Rebate800OrdinaryBoundary902.packed Rebate800OrdinaryScanReads902To904.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads902To904.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay904 : WideCertifiedBlock 25000 904 906
    Rebate800OrdinaryScanReads902To904.packed Rebate800OrdinaryScanReads904To906.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads904To906.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay906 : WideCertifiedBlock 25000 906 908
    Rebate800OrdinaryScanReads904To906.packed Rebate800OrdinaryScanReads906To908.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads906To908.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay908 : WideCertifiedBlock 25000 908 910
    Rebate800OrdinaryScanReads906To908.packed Rebate800OrdinaryScanReads908To910.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads908To910.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay910 : WideCertifiedBlock 25000 910 912
    Rebate800OrdinaryScanReads908To910.packed Rebate800OrdinaryScanReads910To912.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads910To912.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay912 : WideCertifiedBlock 25000 912 914
    Rebate800OrdinaryScanReads910To912.packed Rebate800OrdinaryScanReads912To914.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads912To914.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay914 : WideCertifiedBlock 25000 914 916
    Rebate800OrdinaryScanReads912To914.packed Rebate800OrdinaryScanReads914To916.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads914To916.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay916 : WideCertifiedBlock 25000 916 918
    Rebate800OrdinaryScanReads914To916.packed Rebate800OrdinaryScanReads916To918.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads916To918.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay918 : WideCertifiedBlock 25000 918 920
    Rebate800OrdinaryScanReads916To918.packed Rebate800OrdinaryScanReads918To920.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads918To920.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay920 : WideCertifiedBlock 25000 920 922
    Rebate800OrdinaryScanReads918To920.packed Rebate800OrdinaryScanReads920To922.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads920To922.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay922 : WideCertifiedBlock 25000 922 924
    Rebate800OrdinaryScanReads920To922.packed Rebate800OrdinaryScanReads922To924.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads922To924.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay924 : WideCertifiedBlock 25000 924 926
    Rebate800OrdinaryScanReads922To924.packed Rebate800OrdinaryScanReads924To926.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads924To926.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay926 : WideCertifiedBlock 25000 926 928
    Rebate800OrdinaryScanReads924To926.packed Rebate800OrdinaryScanReads926To928.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads926To928.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay928 : WideCertifiedBlock 25000 928 930
    Rebate800OrdinaryScanReads926To928.packed Rebate800OrdinaryScanReads928To930.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads928To930.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay930 : WideCertifiedBlock 25000 930 932
    Rebate800OrdinaryScanReads928To930.packed Rebate800OrdinaryScanReads930To932.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads930To932.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay932 : WideCertifiedBlock 25000 932 934
    Rebate800OrdinaryScanReads930To932.packed Rebate800OrdinaryScanReads932To934.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads932To934.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay934 : WideCertifiedBlock 25000 934 936
    Rebate800OrdinaryBoundary934.packed Rebate800OrdinaryScanReads934To936.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads934To936.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay936 : WideCertifiedBlock 25000 936 938
    Rebate800OrdinaryScanReads934To936.packed Rebate800OrdinaryScanReads936To938.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads936To938.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay938 : WideCertifiedBlock 25000 938 940
    Rebate800OrdinaryScanReads936To938.packed Rebate800OrdinaryScanReads938To940.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads938To940.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay940 : WideCertifiedBlock 25000 940 942
    Rebate800OrdinaryScanReads938To940.packed Rebate800OrdinaryScanReads940To942.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads940To942.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay942 : WideCertifiedBlock 25000 942 944
    Rebate800OrdinaryScanReads940To942.packed Rebate800OrdinaryScanReads942To944.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads942To944.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay944 : WideCertifiedBlock 25000 944 946
    Rebate800OrdinaryScanReads942To944.packed Rebate800OrdinaryScanReads944To946.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads944To946.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay946 : WideCertifiedBlock 25000 946 948
    Rebate800OrdinaryScanReads944To946.packed Rebate800OrdinaryScanReads946To948.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads946To948.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay948 : WideCertifiedBlock 25000 948 950
    Rebate800OrdinaryScanReads946To948.packed Rebate800OrdinaryScanReads948To950.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads948To950.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay950 : WideCertifiedBlock 25000 950 952
    Rebate800OrdinaryScanReads948To950.packed Rebate800OrdinaryScanReads950To952.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads950To952.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay952 : WideCertifiedBlock 25000 952 954
    Rebate800OrdinaryScanReads950To952.packed Rebate800OrdinaryScanReads952To954.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads952To954.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay954 : WideCertifiedBlock 25000 954 956
    Rebate800OrdinaryScanReads952To954.packed Rebate800OrdinaryScanReads954To956.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads954To956.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay956 : WideCertifiedBlock 25000 956 958
    Rebate800OrdinaryScanReads954To956.packed Rebate800OrdinaryScanReads956To958.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads956To958.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay958 : WideCertifiedBlock 25000 958 960
    Rebate800OrdinaryScanReads956To958.packed Rebate800OrdinaryScanReads958To960.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads958To960.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay960 : WideCertifiedBlock 25000 960 962
    Rebate800OrdinaryScanReads958To960.packed Rebate800OrdinaryScanReads960To962.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads960To962.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay962 : WideCertifiedBlock 25000 962 964
    Rebate800OrdinaryScanReads960To962.packed Rebate800OrdinaryScanReads962To964.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads962To964.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay964 : WideCertifiedBlock 25000 964 966
    Rebate800OrdinaryScanReads962To964.packed Rebate800OrdinaryScanReads964To966.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads964To966.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 838 966
    Rebate800OrdinaryBoundary838.packed Rebate800OrdinaryScanReads964To966.packed :=
  replay838 |>.append replay840 |>.append replay842 |>.append replay844 |>.append replay846 |>.append replay848 |>.append replay850 |>.append replay852 |>.append replay854 |>.append replay856 |>.append replay858 |>.append replay860 |>.append replay862 |>.append replay864 |>.append replay866 |>.append replay868 |>.append replay870 |>.append replay872 |>.append replay874 |>.append replay876 |>.append replay878 |>.append replay880 |>.append replay882 |>.append replay884 |>.append replay886 |>.append replay888 |>.append replay890 |>.append replay892 |>.append replay894 |>.append replay896 |>.append replay898 |>.append replay900 |>.append replay902 |>.append replay904 |>.append replay906 |>.append replay908 |>.append replay910 |>.append replay912 |>.append replay914 |>.append replay916 |>.append replay918 |>.append replay920 |>.append replay922 |>.append replay924 |>.append replay926 |>.append replay928 |>.append replay930 |>.append replay932 |>.append replay934 |>.append replay936 |>.append replay938 |>.append replay940 |>.append replay942 |>.append replay944 |>.append replay946 |>.append replay948 |>.append replay950 |>.append replay952 |>.append replay954 |>.append replay956 |>.append replay958 |>.append replay960 |>.append replay962 |>.append replay964

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch838To966
