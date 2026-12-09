import StoppedTrace0To32
import StoppedTrace32To64
import StoppedTrace64To96
import StoppedTrace96To128
import StoppedTrace128To160
import StoppedTrace160To192
import StoppedTrace192To224
import StoppedTrace224To256
import StoppedTrace256To288
import StoppedTrace288To320
import StoppedTrace320To352
import StoppedTrace352To384
import StoppedTrace384To416
import StoppedTrace416To448
import StoppedTrace448To480
import StoppedTrace480To512
import StoppedTrace512To544
import StoppedTrace544To576
import StoppedTrace576To608
import StoppedTrace608To640
import StoppedTrace640To672
import StoppedTrace672To704
import StoppedTrace704To736
import StoppedTrace736To768
import StoppedTrace768To800
import StoppedTrace800To832
import StoppedTrace832To864
import StoppedTrace864To896
import StoppedTrace896To928
import StoppedTrace928To960
import StoppedTrace960To992
import StoppedTrace992To1024
import StoppedTrace1024To1056
import StoppedTrace1056To1088
import StoppedTrace1088To1120
import StoppedTrace1120To1152
import StoppedTrace1152To1184
import StoppedTrace1184To1216
import StoppedTrace1216To1248
import StoppedTrace1248To1280
import StoppedTrace1280To1312
import StoppedTrace1312To1344
import StoppedTrace1344To1376
import StoppedTrace1376To1408
import StoppedTrace1408To1440
import StoppedTrace1440To1472
import StoppedTrace1472To1504
import StoppedTrace1504To1536
import StoppedTrace1536To1568
import StoppedTrace1568To1600
import StoppedTrace1600To1632
import StoppedTrace1632To1664
import StoppedTrace1664To1696
import StoppedTrace1696To1728
import StoppedTrace1728To1760
import StoppedTrace1760To1792
import StoppedTrace1792To1824
import StoppedTrace1824To1856
import StoppedTrace1856To1888
import StoppedTrace1888To1920
import StoppedTrace1920To1952
import StoppedTrace1952To1984
import StoppedTrace1984To2016
import StoppedTrace2016To2048
import StoppedTrace2048To2080
import StoppedTrace2080To2112
import StoppedTrace2112To2144
import StoppedTrace2144To2176
import StoppedTrace2176To2208
import StoppedTrace2208To2240
import StoppedTrace2240To2272
import StoppedTrace2272To2304
import StoppedTrace2304To2336
import StoppedTrace2336To2368
import StoppedTrace2368To2400
import StoppedTrace2400To2432
import StoppedTrace2432To2464
import StoppedTrace2464To2496
import StoppedTrace2496To2528
import StoppedTrace2528To2560
import StoppedTrace2560To2580
import CoupledRows
import WordCertificate

namespace OppermannP2.CoupledLattice.Packed.StoppedTraceAssembled

open CoupledSingleton Route HalfTerminalQuadratic Shared HardColumns

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000

def initial : State := Trace0To32.initial

private theorem through32 :
    stoppedRun 0 initial 32 = some Trace0To32.terminal :=
  Trace0To32.checked

private theorem shared32 : Trace0To32.terminal = Trace32To64.initial :=
  packedCheck% "shared stopped state at stage 32"

private theorem entry32 : stoppedRun 0 initial 32 = some Trace32To64.initial := by
  rw [← shared32]
  exact through32

private theorem through64 :
    stoppedRun 0 initial 64 = some Trace32To64.terminal :=
  stoppedRun_join (start:=0) (m:=32) (n:=32)
    entry32 Trace32To64.checked

private theorem shared64 : Trace32To64.terminal = Trace64To96.initial :=
  packedCheck% "shared stopped state at stage 64"

private theorem entry64 : stoppedRun 0 initial 64 = some Trace64To96.initial := by
  rw [← shared64]
  exact through64

private theorem through96 :
    stoppedRun 0 initial 96 = some Trace64To96.terminal :=
  stoppedRun_join (start:=0) (m:=64) (n:=32)
    entry64 Trace64To96.checked

private theorem shared96 : Trace64To96.terminal = Trace96To128.initial :=
  packedCheck% "shared stopped state at stage 96"

private theorem entry96 : stoppedRun 0 initial 96 = some Trace96To128.initial := by
  rw [← shared96]
  exact through96

private theorem through128 :
    stoppedRun 0 initial 128 = some Trace96To128.terminal :=
  stoppedRun_join (start:=0) (m:=96) (n:=32)
    entry96 Trace96To128.checked

private theorem shared128 : Trace96To128.terminal = Trace128To160.initial :=
  packedCheck% "shared stopped state at stage 128"

private theorem entry128 : stoppedRun 0 initial 128 = some Trace128To160.initial := by
  rw [← shared128]
  exact through128

private theorem through160 :
    stoppedRun 0 initial 160 = some Trace128To160.terminal :=
  stoppedRun_join (start:=0) (m:=128) (n:=32)
    entry128 Trace128To160.checked

private theorem shared160 : Trace128To160.terminal = Trace160To192.initial :=
  packedCheck% "shared stopped state at stage 160"

private theorem entry160 : stoppedRun 0 initial 160 = some Trace160To192.initial := by
  rw [← shared160]
  exact through160

private theorem through192 :
    stoppedRun 0 initial 192 = some Trace160To192.terminal :=
  stoppedRun_join (start:=0) (m:=160) (n:=32)
    entry160 Trace160To192.checked

private theorem shared192 : Trace160To192.terminal = Trace192To224.initial :=
  packedCheck% "shared stopped state at stage 192"

private theorem entry192 : stoppedRun 0 initial 192 = some Trace192To224.initial := by
  rw [← shared192]
  exact through192

private theorem through224 :
    stoppedRun 0 initial 224 = some Trace192To224.terminal :=
  stoppedRun_join (start:=0) (m:=192) (n:=32)
    entry192 Trace192To224.checked

private theorem shared224 : Trace192To224.terminal = Trace224To256.initial :=
  packedCheck% "shared stopped state at stage 224"

private theorem entry224 : stoppedRun 0 initial 224 = some Trace224To256.initial := by
  rw [← shared224]
  exact through224

private theorem through256 :
    stoppedRun 0 initial 256 = some Trace224To256.terminal :=
  stoppedRun_join (start:=0) (m:=224) (n:=32)
    entry224 Trace224To256.checked

private theorem shared256 : Trace224To256.terminal = Trace256To288.initial :=
  packedCheck% "shared stopped state at stage 256"

private theorem entry256 : stoppedRun 0 initial 256 = some Trace256To288.initial := by
  rw [← shared256]
  exact through256

private theorem through288 :
    stoppedRun 0 initial 288 = some Trace256To288.terminal :=
  stoppedRun_join (start:=0) (m:=256) (n:=32)
    entry256 Trace256To288.checked

private theorem shared288 : Trace256To288.terminal = Trace288To320.initial :=
  packedCheck% "shared stopped state at stage 288"

private theorem entry288 : stoppedRun 0 initial 288 = some Trace288To320.initial := by
  rw [← shared288]
  exact through288

private theorem through320 :
    stoppedRun 0 initial 320 = some Trace288To320.terminal :=
  stoppedRun_join (start:=0) (m:=288) (n:=32)
    entry288 Trace288To320.checked

private theorem shared320 : Trace288To320.terminal = Trace320To352.initial :=
  packedCheck% "shared stopped state at stage 320"

private theorem entry320 : stoppedRun 0 initial 320 = some Trace320To352.initial := by
  rw [← shared320]
  exact through320

private theorem through352 :
    stoppedRun 0 initial 352 = some Trace320To352.terminal :=
  stoppedRun_join (start:=0) (m:=320) (n:=32)
    entry320 Trace320To352.checked

private theorem shared352 : Trace320To352.terminal = Trace352To384.initial :=
  packedCheck% "shared stopped state at stage 352"

private theorem entry352 : stoppedRun 0 initial 352 = some Trace352To384.initial := by
  rw [← shared352]
  exact through352

private theorem through384 :
    stoppedRun 0 initial 384 = some Trace352To384.terminal :=
  stoppedRun_join (start:=0) (m:=352) (n:=32)
    entry352 Trace352To384.checked

private theorem shared384 : Trace352To384.terminal = Trace384To416.initial :=
  packedCheck% "shared stopped state at stage 384"

private theorem entry384 : stoppedRun 0 initial 384 = some Trace384To416.initial := by
  rw [← shared384]
  exact through384

private theorem through416 :
    stoppedRun 0 initial 416 = some Trace384To416.terminal :=
  stoppedRun_join (start:=0) (m:=384) (n:=32)
    entry384 Trace384To416.checked

private theorem shared416 : Trace384To416.terminal = Trace416To448.initial :=
  packedCheck% "shared stopped state at stage 416"

private theorem entry416 : stoppedRun 0 initial 416 = some Trace416To448.initial := by
  rw [← shared416]
  exact through416

private theorem through448 :
    stoppedRun 0 initial 448 = some Trace416To448.terminal :=
  stoppedRun_join (start:=0) (m:=416) (n:=32)
    entry416 Trace416To448.checked

private theorem shared448 : Trace416To448.terminal = Trace448To480.initial :=
  packedCheck% "shared stopped state at stage 448"

private theorem entry448 : stoppedRun 0 initial 448 = some Trace448To480.initial := by
  rw [← shared448]
  exact through448

private theorem through480 :
    stoppedRun 0 initial 480 = some Trace448To480.terminal :=
  stoppedRun_join (start:=0) (m:=448) (n:=32)
    entry448 Trace448To480.checked

private theorem shared480 : Trace448To480.terminal = Trace480To512.initial :=
  packedCheck% "shared stopped state at stage 480"

private theorem entry480 : stoppedRun 0 initial 480 = some Trace480To512.initial := by
  rw [← shared480]
  exact through480

private theorem through512 :
    stoppedRun 0 initial 512 = some Trace480To512.terminal :=
  stoppedRun_join (start:=0) (m:=480) (n:=32)
    entry480 Trace480To512.checked

private theorem shared512 : Trace480To512.terminal = Trace512To544.initial :=
  packedCheck% "shared stopped state at stage 512"

private theorem entry512 : stoppedRun 0 initial 512 = some Trace512To544.initial := by
  rw [← shared512]
  exact through512

private theorem through544 :
    stoppedRun 0 initial 544 = some Trace512To544.terminal :=
  stoppedRun_join (start:=0) (m:=512) (n:=32)
    entry512 Trace512To544.checked

private theorem shared544 : Trace512To544.terminal = Trace544To576.initial :=
  packedCheck% "shared stopped state at stage 544"

private theorem entry544 : stoppedRun 0 initial 544 = some Trace544To576.initial := by
  rw [← shared544]
  exact through544

private theorem through576 :
    stoppedRun 0 initial 576 = some Trace544To576.terminal :=
  stoppedRun_join (start:=0) (m:=544) (n:=32)
    entry544 Trace544To576.checked

private theorem shared576 : Trace544To576.terminal = Trace576To608.initial :=
  packedCheck% "shared stopped state at stage 576"

private theorem entry576 : stoppedRun 0 initial 576 = some Trace576To608.initial := by
  rw [← shared576]
  exact through576

private theorem through608 :
    stoppedRun 0 initial 608 = some Trace576To608.terminal :=
  stoppedRun_join (start:=0) (m:=576) (n:=32)
    entry576 Trace576To608.checked

private theorem shared608 : Trace576To608.terminal = Trace608To640.initial :=
  packedCheck% "shared stopped state at stage 608"

private theorem entry608 : stoppedRun 0 initial 608 = some Trace608To640.initial := by
  rw [← shared608]
  exact through608

private theorem through640 :
    stoppedRun 0 initial 640 = some Trace608To640.terminal :=
  stoppedRun_join (start:=0) (m:=608) (n:=32)
    entry608 Trace608To640.checked

private theorem shared640 : Trace608To640.terminal = Trace640To672.initial :=
  packedCheck% "shared stopped state at stage 640"

private theorem entry640 : stoppedRun 0 initial 640 = some Trace640To672.initial := by
  rw [← shared640]
  exact through640

private theorem through672 :
    stoppedRun 0 initial 672 = some Trace640To672.terminal :=
  stoppedRun_join (start:=0) (m:=640) (n:=32)
    entry640 Trace640To672.checked

private theorem shared672 : Trace640To672.terminal = Trace672To704.initial :=
  packedCheck% "shared stopped state at stage 672"

private theorem entry672 : stoppedRun 0 initial 672 = some Trace672To704.initial := by
  rw [← shared672]
  exact through672

private theorem through704 :
    stoppedRun 0 initial 704 = some Trace672To704.terminal :=
  stoppedRun_join (start:=0) (m:=672) (n:=32)
    entry672 Trace672To704.checked

private theorem shared704 : Trace672To704.terminal = Trace704To736.initial :=
  packedCheck% "shared stopped state at stage 704"

private theorem entry704 : stoppedRun 0 initial 704 = some Trace704To736.initial := by
  rw [← shared704]
  exact through704

private theorem through736 :
    stoppedRun 0 initial 736 = some Trace704To736.terminal :=
  stoppedRun_join (start:=0) (m:=704) (n:=32)
    entry704 Trace704To736.checked

private theorem shared736 : Trace704To736.terminal = Trace736To768.initial :=
  packedCheck% "shared stopped state at stage 736"

private theorem entry736 : stoppedRun 0 initial 736 = some Trace736To768.initial := by
  rw [← shared736]
  exact through736

private theorem through768 :
    stoppedRun 0 initial 768 = some Trace736To768.terminal :=
  stoppedRun_join (start:=0) (m:=736) (n:=32)
    entry736 Trace736To768.checked

private theorem shared768 : Trace736To768.terminal = Trace768To800.initial :=
  packedCheck% "shared stopped state at stage 768"

private theorem entry768 : stoppedRun 0 initial 768 = some Trace768To800.initial := by
  rw [← shared768]
  exact through768

private theorem through800 :
    stoppedRun 0 initial 800 = some Trace768To800.terminal :=
  stoppedRun_join (start:=0) (m:=768) (n:=32)
    entry768 Trace768To800.checked

private theorem shared800 : Trace768To800.terminal = Trace800To832.initial :=
  packedCheck% "shared stopped state at stage 800"

private theorem entry800 : stoppedRun 0 initial 800 = some Trace800To832.initial := by
  rw [← shared800]
  exact through800

private theorem through832 :
    stoppedRun 0 initial 832 = some Trace800To832.terminal :=
  stoppedRun_join (start:=0) (m:=800) (n:=32)
    entry800 Trace800To832.checked

private theorem shared832 : Trace800To832.terminal = Trace832To864.initial :=
  packedCheck% "shared stopped state at stage 832"

private theorem entry832 : stoppedRun 0 initial 832 = some Trace832To864.initial := by
  rw [← shared832]
  exact through832

private theorem through864 :
    stoppedRun 0 initial 864 = some Trace832To864.terminal :=
  stoppedRun_join (start:=0) (m:=832) (n:=32)
    entry832 Trace832To864.checked

private theorem shared864 : Trace832To864.terminal = Trace864To896.initial :=
  packedCheck% "shared stopped state at stage 864"

private theorem entry864 : stoppedRun 0 initial 864 = some Trace864To896.initial := by
  rw [← shared864]
  exact through864

private theorem through896 :
    stoppedRun 0 initial 896 = some Trace864To896.terminal :=
  stoppedRun_join (start:=0) (m:=864) (n:=32)
    entry864 Trace864To896.checked

private theorem shared896 : Trace864To896.terminal = Trace896To928.initial :=
  packedCheck% "shared stopped state at stage 896"

private theorem entry896 : stoppedRun 0 initial 896 = some Trace896To928.initial := by
  rw [← shared896]
  exact through896

private theorem through928 :
    stoppedRun 0 initial 928 = some Trace896To928.terminal :=
  stoppedRun_join (start:=0) (m:=896) (n:=32)
    entry896 Trace896To928.checked

private theorem shared928 : Trace896To928.terminal = Trace928To960.initial :=
  packedCheck% "shared stopped state at stage 928"

private theorem entry928 : stoppedRun 0 initial 928 = some Trace928To960.initial := by
  rw [← shared928]
  exact through928

private theorem through960 :
    stoppedRun 0 initial 960 = some Trace928To960.terminal :=
  stoppedRun_join (start:=0) (m:=928) (n:=32)
    entry928 Trace928To960.checked

private theorem shared960 : Trace928To960.terminal = Trace960To992.initial :=
  packedCheck% "shared stopped state at stage 960"

private theorem entry960 : stoppedRun 0 initial 960 = some Trace960To992.initial := by
  rw [← shared960]
  exact through960

private theorem through992 :
    stoppedRun 0 initial 992 = some Trace960To992.terminal :=
  stoppedRun_join (start:=0) (m:=960) (n:=32)
    entry960 Trace960To992.checked

private theorem shared992 : Trace960To992.terminal = Trace992To1024.initial :=
  packedCheck% "shared stopped state at stage 992"

private theorem entry992 : stoppedRun 0 initial 992 = some Trace992To1024.initial := by
  rw [← shared992]
  exact through992

private theorem through1024 :
    stoppedRun 0 initial 1024 = some Trace992To1024.terminal :=
  stoppedRun_join (start:=0) (m:=992) (n:=32)
    entry992 Trace992To1024.checked

private theorem shared1024 : Trace992To1024.terminal = Trace1024To1056.initial :=
  packedCheck% "shared stopped state at stage 1024"

private theorem entry1024 : stoppedRun 0 initial 1024 = some Trace1024To1056.initial := by
  rw [← shared1024]
  exact through1024

private theorem through1056 :
    stoppedRun 0 initial 1056 = some Trace1024To1056.terminal :=
  stoppedRun_join (start:=0) (m:=1024) (n:=32)
    entry1024 Trace1024To1056.checked

private theorem shared1056 : Trace1024To1056.terminal = Trace1056To1088.initial :=
  packedCheck% "shared stopped state at stage 1056"

private theorem entry1056 : stoppedRun 0 initial 1056 = some Trace1056To1088.initial := by
  rw [← shared1056]
  exact through1056

private theorem through1088 :
    stoppedRun 0 initial 1088 = some Trace1056To1088.terminal :=
  stoppedRun_join (start:=0) (m:=1056) (n:=32)
    entry1056 Trace1056To1088.checked

private theorem shared1088 : Trace1056To1088.terminal = Trace1088To1120.initial :=
  packedCheck% "shared stopped state at stage 1088"

private theorem entry1088 : stoppedRun 0 initial 1088 = some Trace1088To1120.initial := by
  rw [← shared1088]
  exact through1088

private theorem through1120 :
    stoppedRun 0 initial 1120 = some Trace1088To1120.terminal :=
  stoppedRun_join (start:=0) (m:=1088) (n:=32)
    entry1088 Trace1088To1120.checked

private theorem shared1120 : Trace1088To1120.terminal = Trace1120To1152.initial :=
  packedCheck% "shared stopped state at stage 1120"

private theorem entry1120 : stoppedRun 0 initial 1120 = some Trace1120To1152.initial := by
  rw [← shared1120]
  exact through1120

private theorem through1152 :
    stoppedRun 0 initial 1152 = some Trace1120To1152.terminal :=
  stoppedRun_join (start:=0) (m:=1120) (n:=32)
    entry1120 Trace1120To1152.checked

private theorem shared1152 : Trace1120To1152.terminal = Trace1152To1184.initial :=
  packedCheck% "shared stopped state at stage 1152"

private theorem entry1152 : stoppedRun 0 initial 1152 = some Trace1152To1184.initial := by
  rw [← shared1152]
  exact through1152

private theorem through1184 :
    stoppedRun 0 initial 1184 = some Trace1152To1184.terminal :=
  stoppedRun_join (start:=0) (m:=1152) (n:=32)
    entry1152 Trace1152To1184.checked

private theorem shared1184 : Trace1152To1184.terminal = Trace1184To1216.initial :=
  packedCheck% "shared stopped state at stage 1184"

private theorem entry1184 : stoppedRun 0 initial 1184 = some Trace1184To1216.initial := by
  rw [← shared1184]
  exact through1184

private theorem through1216 :
    stoppedRun 0 initial 1216 = some Trace1184To1216.terminal :=
  stoppedRun_join (start:=0) (m:=1184) (n:=32)
    entry1184 Trace1184To1216.checked

private theorem shared1216 : Trace1184To1216.terminal = Trace1216To1248.initial :=
  packedCheck% "shared stopped state at stage 1216"

private theorem entry1216 : stoppedRun 0 initial 1216 = some Trace1216To1248.initial := by
  rw [← shared1216]
  exact through1216

private theorem through1248 :
    stoppedRun 0 initial 1248 = some Trace1216To1248.terminal :=
  stoppedRun_join (start:=0) (m:=1216) (n:=32)
    entry1216 Trace1216To1248.checked

private theorem shared1248 : Trace1216To1248.terminal = Trace1248To1280.initial :=
  packedCheck% "shared stopped state at stage 1248"

private theorem entry1248 : stoppedRun 0 initial 1248 = some Trace1248To1280.initial := by
  rw [← shared1248]
  exact through1248

private theorem through1280 :
    stoppedRun 0 initial 1280 = some Trace1248To1280.terminal :=
  stoppedRun_join (start:=0) (m:=1248) (n:=32)
    entry1248 Trace1248To1280.checked

private theorem shared1280 : Trace1248To1280.terminal = Trace1280To1312.initial :=
  packedCheck% "shared stopped state at stage 1280"

private theorem entry1280 : stoppedRun 0 initial 1280 = some Trace1280To1312.initial := by
  rw [← shared1280]
  exact through1280

private theorem through1312 :
    stoppedRun 0 initial 1312 = some Trace1280To1312.terminal :=
  stoppedRun_join (start:=0) (m:=1280) (n:=32)
    entry1280 Trace1280To1312.checked

private theorem shared1312 : Trace1280To1312.terminal = Trace1312To1344.initial :=
  packedCheck% "shared stopped state at stage 1312"

private theorem entry1312 : stoppedRun 0 initial 1312 = some Trace1312To1344.initial := by
  rw [← shared1312]
  exact through1312

private theorem through1344 :
    stoppedRun 0 initial 1344 = some Trace1312To1344.terminal :=
  stoppedRun_join (start:=0) (m:=1312) (n:=32)
    entry1312 Trace1312To1344.checked

private theorem shared1344 : Trace1312To1344.terminal = Trace1344To1376.initial :=
  packedCheck% "shared stopped state at stage 1344"

private theorem entry1344 : stoppedRun 0 initial 1344 = some Trace1344To1376.initial := by
  rw [← shared1344]
  exact through1344

private theorem through1376 :
    stoppedRun 0 initial 1376 = some Trace1344To1376.terminal :=
  stoppedRun_join (start:=0) (m:=1344) (n:=32)
    entry1344 Trace1344To1376.checked

private theorem shared1376 : Trace1344To1376.terminal = Trace1376To1408.initial :=
  packedCheck% "shared stopped state at stage 1376"

private theorem entry1376 : stoppedRun 0 initial 1376 = some Trace1376To1408.initial := by
  rw [← shared1376]
  exact through1376

private theorem through1408 :
    stoppedRun 0 initial 1408 = some Trace1376To1408.terminal :=
  stoppedRun_join (start:=0) (m:=1376) (n:=32)
    entry1376 Trace1376To1408.checked

private theorem shared1408 : Trace1376To1408.terminal = Trace1408To1440.initial :=
  packedCheck% "shared stopped state at stage 1408"

private theorem entry1408 : stoppedRun 0 initial 1408 = some Trace1408To1440.initial := by
  rw [← shared1408]
  exact through1408

private theorem through1440 :
    stoppedRun 0 initial 1440 = some Trace1408To1440.terminal :=
  stoppedRun_join (start:=0) (m:=1408) (n:=32)
    entry1408 Trace1408To1440.checked

private theorem shared1440 : Trace1408To1440.terminal = Trace1440To1472.initial :=
  packedCheck% "shared stopped state at stage 1440"

private theorem entry1440 : stoppedRun 0 initial 1440 = some Trace1440To1472.initial := by
  rw [← shared1440]
  exact through1440

private theorem through1472 :
    stoppedRun 0 initial 1472 = some Trace1440To1472.terminal :=
  stoppedRun_join (start:=0) (m:=1440) (n:=32)
    entry1440 Trace1440To1472.checked

private theorem shared1472 : Trace1440To1472.terminal = Trace1472To1504.initial :=
  packedCheck% "shared stopped state at stage 1472"

private theorem entry1472 : stoppedRun 0 initial 1472 = some Trace1472To1504.initial := by
  rw [← shared1472]
  exact through1472

private theorem through1504 :
    stoppedRun 0 initial 1504 = some Trace1472To1504.terminal :=
  stoppedRun_join (start:=0) (m:=1472) (n:=32)
    entry1472 Trace1472To1504.checked

private theorem shared1504 : Trace1472To1504.terminal = Trace1504To1536.initial :=
  packedCheck% "shared stopped state at stage 1504"

private theorem entry1504 : stoppedRun 0 initial 1504 = some Trace1504To1536.initial := by
  rw [← shared1504]
  exact through1504

private theorem through1536 :
    stoppedRun 0 initial 1536 = some Trace1504To1536.terminal :=
  stoppedRun_join (start:=0) (m:=1504) (n:=32)
    entry1504 Trace1504To1536.checked

private theorem shared1536 : Trace1504To1536.terminal = Trace1536To1568.initial :=
  packedCheck% "shared stopped state at stage 1536"

private theorem entry1536 : stoppedRun 0 initial 1536 = some Trace1536To1568.initial := by
  rw [← shared1536]
  exact through1536

private theorem through1568 :
    stoppedRun 0 initial 1568 = some Trace1536To1568.terminal :=
  stoppedRun_join (start:=0) (m:=1536) (n:=32)
    entry1536 Trace1536To1568.checked

private theorem shared1568 : Trace1536To1568.terminal = Trace1568To1600.initial :=
  packedCheck% "shared stopped state at stage 1568"

private theorem entry1568 : stoppedRun 0 initial 1568 = some Trace1568To1600.initial := by
  rw [← shared1568]
  exact through1568

private theorem through1600 :
    stoppedRun 0 initial 1600 = some Trace1568To1600.terminal :=
  stoppedRun_join (start:=0) (m:=1568) (n:=32)
    entry1568 Trace1568To1600.checked

private theorem shared1600 : Trace1568To1600.terminal = Trace1600To1632.initial :=
  packedCheck% "shared stopped state at stage 1600"

private theorem entry1600 : stoppedRun 0 initial 1600 = some Trace1600To1632.initial := by
  rw [← shared1600]
  exact through1600

private theorem through1632 :
    stoppedRun 0 initial 1632 = some Trace1600To1632.terminal :=
  stoppedRun_join (start:=0) (m:=1600) (n:=32)
    entry1600 Trace1600To1632.checked

private theorem shared1632 : Trace1600To1632.terminal = Trace1632To1664.initial :=
  packedCheck% "shared stopped state at stage 1632"

private theorem entry1632 : stoppedRun 0 initial 1632 = some Trace1632To1664.initial := by
  rw [← shared1632]
  exact through1632

private theorem through1664 :
    stoppedRun 0 initial 1664 = some Trace1632To1664.terminal :=
  stoppedRun_join (start:=0) (m:=1632) (n:=32)
    entry1632 Trace1632To1664.checked

private theorem shared1664 : Trace1632To1664.terminal = Trace1664To1696.initial :=
  packedCheck% "shared stopped state at stage 1664"

private theorem entry1664 : stoppedRun 0 initial 1664 = some Trace1664To1696.initial := by
  rw [← shared1664]
  exact through1664

private theorem through1696 :
    stoppedRun 0 initial 1696 = some Trace1664To1696.terminal :=
  stoppedRun_join (start:=0) (m:=1664) (n:=32)
    entry1664 Trace1664To1696.checked

private theorem shared1696 : Trace1664To1696.terminal = Trace1696To1728.initial :=
  packedCheck% "shared stopped state at stage 1696"

private theorem entry1696 : stoppedRun 0 initial 1696 = some Trace1696To1728.initial := by
  rw [← shared1696]
  exact through1696

private theorem through1728 :
    stoppedRun 0 initial 1728 = some Trace1696To1728.terminal :=
  stoppedRun_join (start:=0) (m:=1696) (n:=32)
    entry1696 Trace1696To1728.checked

private theorem shared1728 : Trace1696To1728.terminal = Trace1728To1760.initial :=
  packedCheck% "shared stopped state at stage 1728"

private theorem entry1728 : stoppedRun 0 initial 1728 = some Trace1728To1760.initial := by
  rw [← shared1728]
  exact through1728

private theorem through1760 :
    stoppedRun 0 initial 1760 = some Trace1728To1760.terminal :=
  stoppedRun_join (start:=0) (m:=1728) (n:=32)
    entry1728 Trace1728To1760.checked

private theorem shared1760 : Trace1728To1760.terminal = Trace1760To1792.initial :=
  packedCheck% "shared stopped state at stage 1760"

private theorem entry1760 : stoppedRun 0 initial 1760 = some Trace1760To1792.initial := by
  rw [← shared1760]
  exact through1760

private theorem through1792 :
    stoppedRun 0 initial 1792 = some Trace1760To1792.terminal :=
  stoppedRun_join (start:=0) (m:=1760) (n:=32)
    entry1760 Trace1760To1792.checked

private theorem shared1792 : Trace1760To1792.terminal = Trace1792To1824.initial :=
  packedCheck% "shared stopped state at stage 1792"

private theorem entry1792 : stoppedRun 0 initial 1792 = some Trace1792To1824.initial := by
  rw [← shared1792]
  exact through1792

private theorem through1824 :
    stoppedRun 0 initial 1824 = some Trace1792To1824.terminal :=
  stoppedRun_join (start:=0) (m:=1792) (n:=32)
    entry1792 Trace1792To1824.checked

private theorem shared1824 : Trace1792To1824.terminal = Trace1824To1856.initial :=
  packedCheck% "shared stopped state at stage 1824"

private theorem entry1824 : stoppedRun 0 initial 1824 = some Trace1824To1856.initial := by
  rw [← shared1824]
  exact through1824

private theorem through1856 :
    stoppedRun 0 initial 1856 = some Trace1824To1856.terminal :=
  stoppedRun_join (start:=0) (m:=1824) (n:=32)
    entry1824 Trace1824To1856.checked

private theorem shared1856 : Trace1824To1856.terminal = Trace1856To1888.initial :=
  packedCheck% "shared stopped state at stage 1856"

private theorem entry1856 : stoppedRun 0 initial 1856 = some Trace1856To1888.initial := by
  rw [← shared1856]
  exact through1856

private theorem through1888 :
    stoppedRun 0 initial 1888 = some Trace1856To1888.terminal :=
  stoppedRun_join (start:=0) (m:=1856) (n:=32)
    entry1856 Trace1856To1888.checked

private theorem shared1888 : Trace1856To1888.terminal = Trace1888To1920.initial :=
  packedCheck% "shared stopped state at stage 1888"

private theorem entry1888 : stoppedRun 0 initial 1888 = some Trace1888To1920.initial := by
  rw [← shared1888]
  exact through1888

private theorem through1920 :
    stoppedRun 0 initial 1920 = some Trace1888To1920.terminal :=
  stoppedRun_join (start:=0) (m:=1888) (n:=32)
    entry1888 Trace1888To1920.checked

private theorem shared1920 : Trace1888To1920.terminal = Trace1920To1952.initial :=
  packedCheck% "shared stopped state at stage 1920"

private theorem entry1920 : stoppedRun 0 initial 1920 = some Trace1920To1952.initial := by
  rw [← shared1920]
  exact through1920

private theorem through1952 :
    stoppedRun 0 initial 1952 = some Trace1920To1952.terminal :=
  stoppedRun_join (start:=0) (m:=1920) (n:=32)
    entry1920 Trace1920To1952.checked

private theorem shared1952 : Trace1920To1952.terminal = Trace1952To1984.initial :=
  packedCheck% "shared stopped state at stage 1952"

private theorem entry1952 : stoppedRun 0 initial 1952 = some Trace1952To1984.initial := by
  rw [← shared1952]
  exact through1952

private theorem through1984 :
    stoppedRun 0 initial 1984 = some Trace1952To1984.terminal :=
  stoppedRun_join (start:=0) (m:=1952) (n:=32)
    entry1952 Trace1952To1984.checked

private theorem shared1984 : Trace1952To1984.terminal = Trace1984To2016.initial :=
  packedCheck% "shared stopped state at stage 1984"

private theorem entry1984 : stoppedRun 0 initial 1984 = some Trace1984To2016.initial := by
  rw [← shared1984]
  exact through1984

private theorem through2016 :
    stoppedRun 0 initial 2016 = some Trace1984To2016.terminal :=
  stoppedRun_join (start:=0) (m:=1984) (n:=32)
    entry1984 Trace1984To2016.checked

private theorem shared2016 : Trace1984To2016.terminal = Trace2016To2048.initial :=
  packedCheck% "shared stopped state at stage 2016"

private theorem entry2016 : stoppedRun 0 initial 2016 = some Trace2016To2048.initial := by
  rw [← shared2016]
  exact through2016

private theorem through2048 :
    stoppedRun 0 initial 2048 = some Trace2016To2048.terminal :=
  stoppedRun_join (start:=0) (m:=2016) (n:=32)
    entry2016 Trace2016To2048.checked

private theorem shared2048 : Trace2016To2048.terminal = Trace2048To2080.initial :=
  packedCheck% "shared stopped state at stage 2048"

private theorem entry2048 : stoppedRun 0 initial 2048 = some Trace2048To2080.initial := by
  rw [← shared2048]
  exact through2048

private theorem through2080 :
    stoppedRun 0 initial 2080 = some Trace2048To2080.terminal :=
  stoppedRun_join (start:=0) (m:=2048) (n:=32)
    entry2048 Trace2048To2080.checked

private theorem shared2080 : Trace2048To2080.terminal = Trace2080To2112.initial :=
  packedCheck% "shared stopped state at stage 2080"

private theorem entry2080 : stoppedRun 0 initial 2080 = some Trace2080To2112.initial := by
  rw [← shared2080]
  exact through2080

private theorem through2112 :
    stoppedRun 0 initial 2112 = some Trace2080To2112.terminal :=
  stoppedRun_join (start:=0) (m:=2080) (n:=32)
    entry2080 Trace2080To2112.checked

private theorem shared2112 : Trace2080To2112.terminal = Trace2112To2144.initial :=
  packedCheck% "shared stopped state at stage 2112"

private theorem entry2112 : stoppedRun 0 initial 2112 = some Trace2112To2144.initial := by
  rw [← shared2112]
  exact through2112

private theorem through2144 :
    stoppedRun 0 initial 2144 = some Trace2112To2144.terminal :=
  stoppedRun_join (start:=0) (m:=2112) (n:=32)
    entry2112 Trace2112To2144.checked

private theorem shared2144 : Trace2112To2144.terminal = Trace2144To2176.initial :=
  packedCheck% "shared stopped state at stage 2144"

private theorem entry2144 : stoppedRun 0 initial 2144 = some Trace2144To2176.initial := by
  rw [← shared2144]
  exact through2144

private theorem through2176 :
    stoppedRun 0 initial 2176 = some Trace2144To2176.terminal :=
  stoppedRun_join (start:=0) (m:=2144) (n:=32)
    entry2144 Trace2144To2176.checked

private theorem shared2176 : Trace2144To2176.terminal = Trace2176To2208.initial :=
  packedCheck% "shared stopped state at stage 2176"

private theorem entry2176 : stoppedRun 0 initial 2176 = some Trace2176To2208.initial := by
  rw [← shared2176]
  exact through2176

private theorem through2208 :
    stoppedRun 0 initial 2208 = some Trace2176To2208.terminal :=
  stoppedRun_join (start:=0) (m:=2176) (n:=32)
    entry2176 Trace2176To2208.checked

private theorem shared2208 : Trace2176To2208.terminal = Trace2208To2240.initial :=
  packedCheck% "shared stopped state at stage 2208"

private theorem entry2208 : stoppedRun 0 initial 2208 = some Trace2208To2240.initial := by
  rw [← shared2208]
  exact through2208

private theorem through2240 :
    stoppedRun 0 initial 2240 = some Trace2208To2240.terminal :=
  stoppedRun_join (start:=0) (m:=2208) (n:=32)
    entry2208 Trace2208To2240.checked

private theorem shared2240 : Trace2208To2240.terminal = Trace2240To2272.initial :=
  packedCheck% "shared stopped state at stage 2240"

private theorem entry2240 : stoppedRun 0 initial 2240 = some Trace2240To2272.initial := by
  rw [← shared2240]
  exact through2240

private theorem through2272 :
    stoppedRun 0 initial 2272 = some Trace2240To2272.terminal :=
  stoppedRun_join (start:=0) (m:=2240) (n:=32)
    entry2240 Trace2240To2272.checked

private theorem shared2272 : Trace2240To2272.terminal = Trace2272To2304.initial :=
  packedCheck% "shared stopped state at stage 2272"

private theorem entry2272 : stoppedRun 0 initial 2272 = some Trace2272To2304.initial := by
  rw [← shared2272]
  exact through2272

private theorem through2304 :
    stoppedRun 0 initial 2304 = some Trace2272To2304.terminal :=
  stoppedRun_join (start:=0) (m:=2272) (n:=32)
    entry2272 Trace2272To2304.checked

private theorem shared2304 : Trace2272To2304.terminal = Trace2304To2336.initial :=
  packedCheck% "shared stopped state at stage 2304"

private theorem entry2304 : stoppedRun 0 initial 2304 = some Trace2304To2336.initial := by
  rw [← shared2304]
  exact through2304

private theorem through2336 :
    stoppedRun 0 initial 2336 = some Trace2304To2336.terminal :=
  stoppedRun_join (start:=0) (m:=2304) (n:=32)
    entry2304 Trace2304To2336.checked

private theorem shared2336 : Trace2304To2336.terminal = Trace2336To2368.initial :=
  packedCheck% "shared stopped state at stage 2336"

private theorem entry2336 : stoppedRun 0 initial 2336 = some Trace2336To2368.initial := by
  rw [← shared2336]
  exact through2336

private theorem through2368 :
    stoppedRun 0 initial 2368 = some Trace2336To2368.terminal :=
  stoppedRun_join (start:=0) (m:=2336) (n:=32)
    entry2336 Trace2336To2368.checked

private theorem shared2368 : Trace2336To2368.terminal = Trace2368To2400.initial :=
  packedCheck% "shared stopped state at stage 2368"

private theorem entry2368 : stoppedRun 0 initial 2368 = some Trace2368To2400.initial := by
  rw [← shared2368]
  exact through2368

private theorem through2400 :
    stoppedRun 0 initial 2400 = some Trace2368To2400.terminal :=
  stoppedRun_join (start:=0) (m:=2368) (n:=32)
    entry2368 Trace2368To2400.checked

private theorem shared2400 : Trace2368To2400.terminal = Trace2400To2432.initial :=
  packedCheck% "shared stopped state at stage 2400"

private theorem entry2400 : stoppedRun 0 initial 2400 = some Trace2400To2432.initial := by
  rw [← shared2400]
  exact through2400

private theorem through2432 :
    stoppedRun 0 initial 2432 = some Trace2400To2432.terminal :=
  stoppedRun_join (start:=0) (m:=2400) (n:=32)
    entry2400 Trace2400To2432.checked

private theorem shared2432 : Trace2400To2432.terminal = Trace2432To2464.initial :=
  packedCheck% "shared stopped state at stage 2432"

private theorem entry2432 : stoppedRun 0 initial 2432 = some Trace2432To2464.initial := by
  rw [← shared2432]
  exact through2432

private theorem through2464 :
    stoppedRun 0 initial 2464 = some Trace2432To2464.terminal :=
  stoppedRun_join (start:=0) (m:=2432) (n:=32)
    entry2432 Trace2432To2464.checked

private theorem shared2464 : Trace2432To2464.terminal = Trace2464To2496.initial :=
  packedCheck% "shared stopped state at stage 2464"

private theorem entry2464 : stoppedRun 0 initial 2464 = some Trace2464To2496.initial := by
  rw [← shared2464]
  exact through2464

private theorem through2496 :
    stoppedRun 0 initial 2496 = some Trace2464To2496.terminal :=
  stoppedRun_join (start:=0) (m:=2464) (n:=32)
    entry2464 Trace2464To2496.checked

private theorem shared2496 : Trace2464To2496.terminal = Trace2496To2528.initial :=
  packedCheck% "shared stopped state at stage 2496"

private theorem entry2496 : stoppedRun 0 initial 2496 = some Trace2496To2528.initial := by
  rw [← shared2496]
  exact through2496

private theorem through2528 :
    stoppedRun 0 initial 2528 = some Trace2496To2528.terminal :=
  stoppedRun_join (start:=0) (m:=2496) (n:=32)
    entry2496 Trace2496To2528.checked

private theorem shared2528 : Trace2496To2528.terminal = Trace2528To2560.initial :=
  packedCheck% "shared stopped state at stage 2528"

private theorem entry2528 : stoppedRun 0 initial 2528 = some Trace2528To2560.initial := by
  rw [← shared2528]
  exact through2528

private theorem through2560 :
    stoppedRun 0 initial 2560 = some Trace2528To2560.terminal :=
  stoppedRun_join (start:=0) (m:=2528) (n:=32)
    entry2528 Trace2528To2560.checked

private theorem shared2560 : Trace2528To2560.terminal = Trace2560To2580.initial :=
  packedCheck% "shared stopped state at stage 2560"

private theorem entry2560 : stoppedRun 0 initial 2560 = some Trace2560To2580.initial := by
  rw [← shared2560]
  exact through2560

private theorem through2580 :
    stoppedRun 0 initial 2580 = some Trace2560To2580.terminal :=
  stoppedRun_join (start:=0) (m:=2560) (n:=20)
    entry2560 Trace2560To2580.checked

private theorem actual_seed_word : initial.hard = PromotedCutoff.exported :=
  packedCheck% "certified ordinary seed for the assembled trace"

theorem verifiedSeed : Refines (Frame.seed ordinarySeed center) initial.frame := by
  have verified := seedState_refines Trace0To32.seedChecked
  change Refines (Frame.seed (table initial.hard) center) initial.frame at verified
  rw [actual_seed_word, PromotedCutoff.actual_seed] at verified
  exact verified

def frames (i : ℕ) : Frame := (atStopped 0 initial i).frame

theorem replay : StoppedReplay ordinarySeed frames 2580 :=
  stoppedReplay_of_run verifiedSeed through2580

theorem verifiedTrace : VerifiedFrames frames 2580 :=
  fun mass seed i live => replay.sound mass seed i live

theorem frame0 : frames 0 = OppermannP2.CoupledLattice.Packed.Trace0To32.state0.frame :=
  rfl

theorem frame4 : frames 4 = OppermannP2.CoupledLattice.Packed.Trace0To32.state4.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo4)

theorem frame8 : frames 8 = OppermannP2.CoupledLattice.Packed.Trace0To32.state8.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo8)

theorem frame12 : frames 12 = OppermannP2.CoupledLattice.Packed.Trace0To32.state12.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo12)

theorem frame16 : frames 16 = OppermannP2.CoupledLattice.Packed.Trace0To32.state16.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo16)

theorem frame20 : frames 20 = OppermannP2.CoupledLattice.Packed.Trace0To32.state20.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo20)

theorem frame24 : frames 24 = OppermannP2.CoupledLattice.Packed.Trace0To32.state24.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo24)

theorem frame28 : frames 28 = OppermannP2.CoupledLattice.Packed.Trace0To32.state28.frame :=
  congrArg State.frame (atStopped_eq Trace0To32.prefixTo28)

theorem frame32 : frames 32 = OppermannP2.CoupledLattice.Packed.Trace32To64.state32.frame :=
  congrArg State.frame (atStopped_eq entry32)

theorem frame36 : frames 36 = OppermannP2.CoupledLattice.Packed.Trace32To64.state36.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=4) entry32 Trace32To64.prefixTo36))

theorem frame40 : frames 40 = OppermannP2.CoupledLattice.Packed.Trace32To64.state40.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=8) entry32 Trace32To64.prefixTo40))

theorem frame44 : frames 44 = OppermannP2.CoupledLattice.Packed.Trace32To64.state44.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=12) entry32 Trace32To64.prefixTo44))

theorem frame48 : frames 48 = OppermannP2.CoupledLattice.Packed.Trace32To64.state48.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=16) entry32 Trace32To64.prefixTo48))

theorem frame52 : frames 52 = OppermannP2.CoupledLattice.Packed.Trace32To64.state52.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=20) entry32 Trace32To64.prefixTo52))

theorem frame56 : frames 56 = OppermannP2.CoupledLattice.Packed.Trace32To64.state56.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=24) entry32 Trace32To64.prefixTo56))

theorem frame60 : frames 60 = OppermannP2.CoupledLattice.Packed.Trace32To64.state60.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=32) (n:=28) entry32 Trace32To64.prefixTo60))

theorem frame64 : frames 64 = OppermannP2.CoupledLattice.Packed.Trace64To96.state64.frame :=
  congrArg State.frame (atStopped_eq entry64)

theorem frame68 : frames 68 = OppermannP2.CoupledLattice.Packed.Trace64To96.state68.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=4) entry64 Trace64To96.prefixTo68))

theorem frame72 : frames 72 = OppermannP2.CoupledLattice.Packed.Trace64To96.state72.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=8) entry64 Trace64To96.prefixTo72))

theorem frame76 : frames 76 = OppermannP2.CoupledLattice.Packed.Trace64To96.state76.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=12) entry64 Trace64To96.prefixTo76))

theorem frame80 : frames 80 = OppermannP2.CoupledLattice.Packed.Trace64To96.state80.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=16) entry64 Trace64To96.prefixTo80))

theorem frame84 : frames 84 = OppermannP2.CoupledLattice.Packed.Trace64To96.state84.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=20) entry64 Trace64To96.prefixTo84))

theorem frame88 : frames 88 = OppermannP2.CoupledLattice.Packed.Trace64To96.state88.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=24) entry64 Trace64To96.prefixTo88))

theorem frame92 : frames 92 = OppermannP2.CoupledLattice.Packed.Trace64To96.state92.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=64) (n:=28) entry64 Trace64To96.prefixTo92))

theorem frame96 : frames 96 = OppermannP2.CoupledLattice.Packed.Trace96To128.state96.frame :=
  congrArg State.frame (atStopped_eq entry96)

theorem frame100 : frames 100 = OppermannP2.CoupledLattice.Packed.Trace96To128.state100.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=4) entry96 Trace96To128.prefixTo100))

theorem frame104 : frames 104 = OppermannP2.CoupledLattice.Packed.Trace96To128.state104.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=8) entry96 Trace96To128.prefixTo104))

theorem frame108 : frames 108 = OppermannP2.CoupledLattice.Packed.Trace96To128.state108.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=12) entry96 Trace96To128.prefixTo108))

theorem frame112 : frames 112 = OppermannP2.CoupledLattice.Packed.Trace96To128.state112.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=16) entry96 Trace96To128.prefixTo112))

theorem frame116 : frames 116 = OppermannP2.CoupledLattice.Packed.Trace96To128.state116.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=20) entry96 Trace96To128.prefixTo116))

theorem frame120 : frames 120 = OppermannP2.CoupledLattice.Packed.Trace96To128.state120.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=24) entry96 Trace96To128.prefixTo120))

theorem frame124 : frames 124 = OppermannP2.CoupledLattice.Packed.Trace96To128.state124.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=96) (n:=28) entry96 Trace96To128.prefixTo124))

theorem frame128 : frames 128 = OppermannP2.CoupledLattice.Packed.Trace128To160.state128.frame :=
  congrArg State.frame (atStopped_eq entry128)

theorem frame132 : frames 132 = OppermannP2.CoupledLattice.Packed.Trace128To160.state132.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=4) entry128 Trace128To160.prefixTo132))

theorem frame136 : frames 136 = OppermannP2.CoupledLattice.Packed.Trace128To160.state136.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=8) entry128 Trace128To160.prefixTo136))

theorem frame140 : frames 140 = OppermannP2.CoupledLattice.Packed.Trace128To160.state140.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=12) entry128 Trace128To160.prefixTo140))

theorem frame144 : frames 144 = OppermannP2.CoupledLattice.Packed.Trace128To160.state144.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=16) entry128 Trace128To160.prefixTo144))

theorem frame148 : frames 148 = OppermannP2.CoupledLattice.Packed.Trace128To160.state148.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=20) entry128 Trace128To160.prefixTo148))

theorem frame152 : frames 152 = OppermannP2.CoupledLattice.Packed.Trace128To160.state152.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=24) entry128 Trace128To160.prefixTo152))

theorem frame156 : frames 156 = OppermannP2.CoupledLattice.Packed.Trace128To160.state156.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=128) (n:=28) entry128 Trace128To160.prefixTo156))

theorem frame160 : frames 160 = OppermannP2.CoupledLattice.Packed.Trace160To192.state160.frame :=
  congrArg State.frame (atStopped_eq entry160)

theorem frame164 : frames 164 = OppermannP2.CoupledLattice.Packed.Trace160To192.state164.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=4) entry160 Trace160To192.prefixTo164))

theorem frame168 : frames 168 = OppermannP2.CoupledLattice.Packed.Trace160To192.state168.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=8) entry160 Trace160To192.prefixTo168))

theorem frame172 : frames 172 = OppermannP2.CoupledLattice.Packed.Trace160To192.state172.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=12) entry160 Trace160To192.prefixTo172))

theorem frame176 : frames 176 = OppermannP2.CoupledLattice.Packed.Trace160To192.state176.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=16) entry160 Trace160To192.prefixTo176))

theorem frame180 : frames 180 = OppermannP2.CoupledLattice.Packed.Trace160To192.state180.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=20) entry160 Trace160To192.prefixTo180))

theorem frame184 : frames 184 = OppermannP2.CoupledLattice.Packed.Trace160To192.state184.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=24) entry160 Trace160To192.prefixTo184))

theorem frame188 : frames 188 = OppermannP2.CoupledLattice.Packed.Trace160To192.state188.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=160) (n:=28) entry160 Trace160To192.prefixTo188))

theorem frame192 : frames 192 = OppermannP2.CoupledLattice.Packed.Trace192To224.state192.frame :=
  congrArg State.frame (atStopped_eq entry192)

theorem frame196 : frames 196 = OppermannP2.CoupledLattice.Packed.Trace192To224.state196.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=4) entry192 Trace192To224.prefixTo196))

theorem frame200 : frames 200 = OppermannP2.CoupledLattice.Packed.Trace192To224.state200.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=8) entry192 Trace192To224.prefixTo200))

theorem frame204 : frames 204 = OppermannP2.CoupledLattice.Packed.Trace192To224.state204.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=12) entry192 Trace192To224.prefixTo204))

theorem frame208 : frames 208 = OppermannP2.CoupledLattice.Packed.Trace192To224.state208.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=16) entry192 Trace192To224.prefixTo208))

theorem frame212 : frames 212 = OppermannP2.CoupledLattice.Packed.Trace192To224.state212.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=20) entry192 Trace192To224.prefixTo212))

theorem frame216 : frames 216 = OppermannP2.CoupledLattice.Packed.Trace192To224.state216.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=24) entry192 Trace192To224.prefixTo216))

theorem frame220 : frames 220 = OppermannP2.CoupledLattice.Packed.Trace192To224.state220.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=192) (n:=28) entry192 Trace192To224.prefixTo220))

theorem frame224 : frames 224 = OppermannP2.CoupledLattice.Packed.Trace224To256.state224.frame :=
  congrArg State.frame (atStopped_eq entry224)

theorem frame228 : frames 228 = OppermannP2.CoupledLattice.Packed.Trace224To256.state228.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=4) entry224 Trace224To256.prefixTo228))

theorem frame232 : frames 232 = OppermannP2.CoupledLattice.Packed.Trace224To256.state232.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=8) entry224 Trace224To256.prefixTo232))

theorem frame236 : frames 236 = OppermannP2.CoupledLattice.Packed.Trace224To256.state236.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=12) entry224 Trace224To256.prefixTo236))

theorem frame240 : frames 240 = OppermannP2.CoupledLattice.Packed.Trace224To256.state240.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=16) entry224 Trace224To256.prefixTo240))

theorem frame244 : frames 244 = OppermannP2.CoupledLattice.Packed.Trace224To256.state244.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=20) entry224 Trace224To256.prefixTo244))

theorem frame248 : frames 248 = OppermannP2.CoupledLattice.Packed.Trace224To256.state248.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=24) entry224 Trace224To256.prefixTo248))

theorem frame252 : frames 252 = OppermannP2.CoupledLattice.Packed.Trace224To256.state252.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=224) (n:=28) entry224 Trace224To256.prefixTo252))

theorem frame256 : frames 256 = OppermannP2.CoupledLattice.Packed.Trace256To288.state256.frame :=
  congrArg State.frame (atStopped_eq entry256)

theorem frame260 : frames 260 = OppermannP2.CoupledLattice.Packed.Trace256To288.state260.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=4) entry256 Trace256To288.prefixTo260))

theorem frame264 : frames 264 = OppermannP2.CoupledLattice.Packed.Trace256To288.state264.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=8) entry256 Trace256To288.prefixTo264))

theorem frame268 : frames 268 = OppermannP2.CoupledLattice.Packed.Trace256To288.state268.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=12) entry256 Trace256To288.prefixTo268))

theorem frame272 : frames 272 = OppermannP2.CoupledLattice.Packed.Trace256To288.state272.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=16) entry256 Trace256To288.prefixTo272))

theorem frame276 : frames 276 = OppermannP2.CoupledLattice.Packed.Trace256To288.state276.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=20) entry256 Trace256To288.prefixTo276))

theorem frame280 : frames 280 = OppermannP2.CoupledLattice.Packed.Trace256To288.state280.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=24) entry256 Trace256To288.prefixTo280))

theorem frame284 : frames 284 = OppermannP2.CoupledLattice.Packed.Trace256To288.state284.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=256) (n:=28) entry256 Trace256To288.prefixTo284))

theorem frame288 : frames 288 = OppermannP2.CoupledLattice.Packed.Trace288To320.state288.frame :=
  congrArg State.frame (atStopped_eq entry288)

theorem frame292 : frames 292 = OppermannP2.CoupledLattice.Packed.Trace288To320.state292.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=4) entry288 Trace288To320.prefixTo292))

theorem frame296 : frames 296 = OppermannP2.CoupledLattice.Packed.Trace288To320.state296.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=8) entry288 Trace288To320.prefixTo296))

theorem frame300 : frames 300 = OppermannP2.CoupledLattice.Packed.Trace288To320.state300.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=12) entry288 Trace288To320.prefixTo300))

theorem frame304 : frames 304 = OppermannP2.CoupledLattice.Packed.Trace288To320.state304.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=16) entry288 Trace288To320.prefixTo304))

theorem frame308 : frames 308 = OppermannP2.CoupledLattice.Packed.Trace288To320.state308.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=20) entry288 Trace288To320.prefixTo308))

theorem frame312 : frames 312 = OppermannP2.CoupledLattice.Packed.Trace288To320.state312.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=24) entry288 Trace288To320.prefixTo312))

theorem frame316 : frames 316 = OppermannP2.CoupledLattice.Packed.Trace288To320.state316.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=288) (n:=28) entry288 Trace288To320.prefixTo316))

theorem frame320 : frames 320 = OppermannP2.CoupledLattice.Packed.Trace320To352.state320.frame :=
  congrArg State.frame (atStopped_eq entry320)

theorem frame324 : frames 324 = OppermannP2.CoupledLattice.Packed.Trace320To352.state324.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=4) entry320 Trace320To352.prefixTo324))

theorem frame328 : frames 328 = OppermannP2.CoupledLattice.Packed.Trace320To352.state328.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=8) entry320 Trace320To352.prefixTo328))

theorem frame332 : frames 332 = OppermannP2.CoupledLattice.Packed.Trace320To352.state332.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=12) entry320 Trace320To352.prefixTo332))

theorem frame336 : frames 336 = OppermannP2.CoupledLattice.Packed.Trace320To352.state336.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=16) entry320 Trace320To352.prefixTo336))

theorem frame340 : frames 340 = OppermannP2.CoupledLattice.Packed.Trace320To352.state340.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=20) entry320 Trace320To352.prefixTo340))

theorem frame344 : frames 344 = OppermannP2.CoupledLattice.Packed.Trace320To352.state344.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=24) entry320 Trace320To352.prefixTo344))

theorem frame348 : frames 348 = OppermannP2.CoupledLattice.Packed.Trace320To352.state348.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=320) (n:=28) entry320 Trace320To352.prefixTo348))

theorem frame352 : frames 352 = OppermannP2.CoupledLattice.Packed.Trace352To384.state352.frame :=
  congrArg State.frame (atStopped_eq entry352)

theorem frame356 : frames 356 = OppermannP2.CoupledLattice.Packed.Trace352To384.state356.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=4) entry352 Trace352To384.prefixTo356))

theorem frame360 : frames 360 = OppermannP2.CoupledLattice.Packed.Trace352To384.state360.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=8) entry352 Trace352To384.prefixTo360))

theorem frame364 : frames 364 = OppermannP2.CoupledLattice.Packed.Trace352To384.state364.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=12) entry352 Trace352To384.prefixTo364))

theorem frame368 : frames 368 = OppermannP2.CoupledLattice.Packed.Trace352To384.state368.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=16) entry352 Trace352To384.prefixTo368))

theorem frame372 : frames 372 = OppermannP2.CoupledLattice.Packed.Trace352To384.state372.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=20) entry352 Trace352To384.prefixTo372))

theorem frame376 : frames 376 = OppermannP2.CoupledLattice.Packed.Trace352To384.state376.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=24) entry352 Trace352To384.prefixTo376))

theorem frame380 : frames 380 = OppermannP2.CoupledLattice.Packed.Trace352To384.state380.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=352) (n:=28) entry352 Trace352To384.prefixTo380))

theorem frame384 : frames 384 = OppermannP2.CoupledLattice.Packed.Trace384To416.state384.frame :=
  congrArg State.frame (atStopped_eq entry384)

theorem frame388 : frames 388 = OppermannP2.CoupledLattice.Packed.Trace384To416.state388.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=4) entry384 Trace384To416.prefixTo388))

theorem frame392 : frames 392 = OppermannP2.CoupledLattice.Packed.Trace384To416.state392.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=8) entry384 Trace384To416.prefixTo392))

theorem frame396 : frames 396 = OppermannP2.CoupledLattice.Packed.Trace384To416.state396.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=12) entry384 Trace384To416.prefixTo396))

theorem frame400 : frames 400 = OppermannP2.CoupledLattice.Packed.Trace384To416.state400.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=16) entry384 Trace384To416.prefixTo400))

theorem frame404 : frames 404 = OppermannP2.CoupledLattice.Packed.Trace384To416.state404.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=20) entry384 Trace384To416.prefixTo404))

theorem frame408 : frames 408 = OppermannP2.CoupledLattice.Packed.Trace384To416.state408.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=24) entry384 Trace384To416.prefixTo408))

theorem frame412 : frames 412 = OppermannP2.CoupledLattice.Packed.Trace384To416.state412.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=384) (n:=28) entry384 Trace384To416.prefixTo412))

theorem frame416 : frames 416 = OppermannP2.CoupledLattice.Packed.Trace416To448.state416.frame :=
  congrArg State.frame (atStopped_eq entry416)

theorem frame420 : frames 420 = OppermannP2.CoupledLattice.Packed.Trace416To448.state420.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=4) entry416 Trace416To448.prefixTo420))

theorem frame424 : frames 424 = OppermannP2.CoupledLattice.Packed.Trace416To448.state424.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=8) entry416 Trace416To448.prefixTo424))

theorem frame428 : frames 428 = OppermannP2.CoupledLattice.Packed.Trace416To448.state428.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=12) entry416 Trace416To448.prefixTo428))

theorem frame432 : frames 432 = OppermannP2.CoupledLattice.Packed.Trace416To448.state432.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=16) entry416 Trace416To448.prefixTo432))

theorem frame436 : frames 436 = OppermannP2.CoupledLattice.Packed.Trace416To448.state436.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=20) entry416 Trace416To448.prefixTo436))

theorem frame440 : frames 440 = OppermannP2.CoupledLattice.Packed.Trace416To448.state440.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=24) entry416 Trace416To448.prefixTo440))

theorem frame444 : frames 444 = OppermannP2.CoupledLattice.Packed.Trace416To448.state444.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=416) (n:=28) entry416 Trace416To448.prefixTo444))

theorem frame448 : frames 448 = OppermannP2.CoupledLattice.Packed.Trace448To480.state448.frame :=
  congrArg State.frame (atStopped_eq entry448)

theorem frame452 : frames 452 = OppermannP2.CoupledLattice.Packed.Trace448To480.state452.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=4) entry448 Trace448To480.prefixTo452))

theorem frame456 : frames 456 = OppermannP2.CoupledLattice.Packed.Trace448To480.state456.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=8) entry448 Trace448To480.prefixTo456))

theorem frame460 : frames 460 = OppermannP2.CoupledLattice.Packed.Trace448To480.state460.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=12) entry448 Trace448To480.prefixTo460))

theorem frame464 : frames 464 = OppermannP2.CoupledLattice.Packed.Trace448To480.state464.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=16) entry448 Trace448To480.prefixTo464))

theorem frame468 : frames 468 = OppermannP2.CoupledLattice.Packed.Trace448To480.state468.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=20) entry448 Trace448To480.prefixTo468))

theorem frame472 : frames 472 = OppermannP2.CoupledLattice.Packed.Trace448To480.state472.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=24) entry448 Trace448To480.prefixTo472))

theorem frame476 : frames 476 = OppermannP2.CoupledLattice.Packed.Trace448To480.state476.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=448) (n:=28) entry448 Trace448To480.prefixTo476))

theorem frame480 : frames 480 = OppermannP2.CoupledLattice.Packed.Trace480To512.state480.frame :=
  congrArg State.frame (atStopped_eq entry480)

theorem frame484 : frames 484 = OppermannP2.CoupledLattice.Packed.Trace480To512.state484.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=4) entry480 Trace480To512.prefixTo484))

theorem frame488 : frames 488 = OppermannP2.CoupledLattice.Packed.Trace480To512.state488.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=8) entry480 Trace480To512.prefixTo488))

theorem frame492 : frames 492 = OppermannP2.CoupledLattice.Packed.Trace480To512.state492.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=12) entry480 Trace480To512.prefixTo492))

theorem frame496 : frames 496 = OppermannP2.CoupledLattice.Packed.Trace480To512.state496.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=16) entry480 Trace480To512.prefixTo496))

theorem frame500 : frames 500 = OppermannP2.CoupledLattice.Packed.Trace480To512.state500.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=20) entry480 Trace480To512.prefixTo500))

theorem frame504 : frames 504 = OppermannP2.CoupledLattice.Packed.Trace480To512.state504.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=24) entry480 Trace480To512.prefixTo504))

theorem frame508 : frames 508 = OppermannP2.CoupledLattice.Packed.Trace480To512.state508.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=480) (n:=28) entry480 Trace480To512.prefixTo508))

theorem frame512 : frames 512 = OppermannP2.CoupledLattice.Packed.Trace512To544.state512.frame :=
  congrArg State.frame (atStopped_eq entry512)

theorem frame516 : frames 516 = OppermannP2.CoupledLattice.Packed.Trace512To544.state516.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=4) entry512 Trace512To544.prefixTo516))

theorem frame520 : frames 520 = OppermannP2.CoupledLattice.Packed.Trace512To544.state520.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=8) entry512 Trace512To544.prefixTo520))

theorem frame524 : frames 524 = OppermannP2.CoupledLattice.Packed.Trace512To544.state524.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=12) entry512 Trace512To544.prefixTo524))

theorem frame528 : frames 528 = OppermannP2.CoupledLattice.Packed.Trace512To544.state528.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=16) entry512 Trace512To544.prefixTo528))

theorem frame532 : frames 532 = OppermannP2.CoupledLattice.Packed.Trace512To544.state532.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=20) entry512 Trace512To544.prefixTo532))

theorem frame536 : frames 536 = OppermannP2.CoupledLattice.Packed.Trace512To544.state536.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=24) entry512 Trace512To544.prefixTo536))

theorem frame540 : frames 540 = OppermannP2.CoupledLattice.Packed.Trace512To544.state540.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=512) (n:=28) entry512 Trace512To544.prefixTo540))

theorem frame544 : frames 544 = OppermannP2.CoupledLattice.Packed.Trace544To576.state544.frame :=
  congrArg State.frame (atStopped_eq entry544)

theorem frame548 : frames 548 = OppermannP2.CoupledLattice.Packed.Trace544To576.state548.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=4) entry544 Trace544To576.prefixTo548))

theorem frame552 : frames 552 = OppermannP2.CoupledLattice.Packed.Trace544To576.state552.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=8) entry544 Trace544To576.prefixTo552))

theorem frame556 : frames 556 = OppermannP2.CoupledLattice.Packed.Trace544To576.state556.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=12) entry544 Trace544To576.prefixTo556))

theorem frame560 : frames 560 = OppermannP2.CoupledLattice.Packed.Trace544To576.state560.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=16) entry544 Trace544To576.prefixTo560))

theorem frame564 : frames 564 = OppermannP2.CoupledLattice.Packed.Trace544To576.state564.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=20) entry544 Trace544To576.prefixTo564))

theorem frame568 : frames 568 = OppermannP2.CoupledLattice.Packed.Trace544To576.state568.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=24) entry544 Trace544To576.prefixTo568))

theorem frame572 : frames 572 = OppermannP2.CoupledLattice.Packed.Trace544To576.state572.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=544) (n:=28) entry544 Trace544To576.prefixTo572))

theorem frame576 : frames 576 = OppermannP2.CoupledLattice.Packed.Trace576To608.state576.frame :=
  congrArg State.frame (atStopped_eq entry576)

theorem frame580 : frames 580 = OppermannP2.CoupledLattice.Packed.Trace576To608.state580.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=4) entry576 Trace576To608.prefixTo580))

theorem frame584 : frames 584 = OppermannP2.CoupledLattice.Packed.Trace576To608.state584.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=8) entry576 Trace576To608.prefixTo584))

theorem frame588 : frames 588 = OppermannP2.CoupledLattice.Packed.Trace576To608.state588.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=12) entry576 Trace576To608.prefixTo588))

theorem frame592 : frames 592 = OppermannP2.CoupledLattice.Packed.Trace576To608.state592.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=16) entry576 Trace576To608.prefixTo592))

theorem frame596 : frames 596 = OppermannP2.CoupledLattice.Packed.Trace576To608.state596.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=20) entry576 Trace576To608.prefixTo596))

theorem frame600 : frames 600 = OppermannP2.CoupledLattice.Packed.Trace576To608.state600.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=24) entry576 Trace576To608.prefixTo600))

theorem frame604 : frames 604 = OppermannP2.CoupledLattice.Packed.Trace576To608.state604.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=576) (n:=28) entry576 Trace576To608.prefixTo604))

theorem frame608 : frames 608 = OppermannP2.CoupledLattice.Packed.Trace608To640.state608.frame :=
  congrArg State.frame (atStopped_eq entry608)

theorem frame612 : frames 612 = OppermannP2.CoupledLattice.Packed.Trace608To640.state612.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=4) entry608 Trace608To640.prefixTo612))

theorem frame616 : frames 616 = OppermannP2.CoupledLattice.Packed.Trace608To640.state616.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=8) entry608 Trace608To640.prefixTo616))

theorem frame620 : frames 620 = OppermannP2.CoupledLattice.Packed.Trace608To640.state620.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=12) entry608 Trace608To640.prefixTo620))

theorem frame624 : frames 624 = OppermannP2.CoupledLattice.Packed.Trace608To640.state624.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=16) entry608 Trace608To640.prefixTo624))

theorem frame628 : frames 628 = OppermannP2.CoupledLattice.Packed.Trace608To640.state628.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=20) entry608 Trace608To640.prefixTo628))

theorem frame632 : frames 632 = OppermannP2.CoupledLattice.Packed.Trace608To640.state632.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=24) entry608 Trace608To640.prefixTo632))

theorem frame636 : frames 636 = OppermannP2.CoupledLattice.Packed.Trace608To640.state636.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=608) (n:=28) entry608 Trace608To640.prefixTo636))

theorem frame640 : frames 640 = OppermannP2.CoupledLattice.Packed.Trace640To672.state640.frame :=
  congrArg State.frame (atStopped_eq entry640)

theorem frame644 : frames 644 = OppermannP2.CoupledLattice.Packed.Trace640To672.state644.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=4) entry640 Trace640To672.prefixTo644))

theorem frame648 : frames 648 = OppermannP2.CoupledLattice.Packed.Trace640To672.state648.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=8) entry640 Trace640To672.prefixTo648))

theorem frame652 : frames 652 = OppermannP2.CoupledLattice.Packed.Trace640To672.state652.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=12) entry640 Trace640To672.prefixTo652))

theorem frame656 : frames 656 = OppermannP2.CoupledLattice.Packed.Trace640To672.state656.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=16) entry640 Trace640To672.prefixTo656))

theorem frame660 : frames 660 = OppermannP2.CoupledLattice.Packed.Trace640To672.state660.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=20) entry640 Trace640To672.prefixTo660))

theorem frame664 : frames 664 = OppermannP2.CoupledLattice.Packed.Trace640To672.state664.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=24) entry640 Trace640To672.prefixTo664))

theorem frame668 : frames 668 = OppermannP2.CoupledLattice.Packed.Trace640To672.state668.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=640) (n:=28) entry640 Trace640To672.prefixTo668))

theorem frame672 : frames 672 = OppermannP2.CoupledLattice.Packed.Trace672To704.state672.frame :=
  congrArg State.frame (atStopped_eq entry672)

theorem frame676 : frames 676 = OppermannP2.CoupledLattice.Packed.Trace672To704.state676.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=4) entry672 Trace672To704.prefixTo676))

theorem frame680 : frames 680 = OppermannP2.CoupledLattice.Packed.Trace672To704.state680.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=8) entry672 Trace672To704.prefixTo680))

theorem frame684 : frames 684 = OppermannP2.CoupledLattice.Packed.Trace672To704.state684.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=12) entry672 Trace672To704.prefixTo684))

theorem frame688 : frames 688 = OppermannP2.CoupledLattice.Packed.Trace672To704.state688.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=16) entry672 Trace672To704.prefixTo688))

theorem frame692 : frames 692 = OppermannP2.CoupledLattice.Packed.Trace672To704.state692.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=20) entry672 Trace672To704.prefixTo692))

theorem frame696 : frames 696 = OppermannP2.CoupledLattice.Packed.Trace672To704.state696.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=24) entry672 Trace672To704.prefixTo696))

theorem frame700 : frames 700 = OppermannP2.CoupledLattice.Packed.Trace672To704.state700.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=672) (n:=28) entry672 Trace672To704.prefixTo700))

theorem frame704 : frames 704 = OppermannP2.CoupledLattice.Packed.Trace704To736.state704.frame :=
  congrArg State.frame (atStopped_eq entry704)

theorem frame708 : frames 708 = OppermannP2.CoupledLattice.Packed.Trace704To736.state708.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=4) entry704 Trace704To736.prefixTo708))

theorem frame712 : frames 712 = OppermannP2.CoupledLattice.Packed.Trace704To736.state712.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=8) entry704 Trace704To736.prefixTo712))

theorem frame716 : frames 716 = OppermannP2.CoupledLattice.Packed.Trace704To736.state716.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=12) entry704 Trace704To736.prefixTo716))

theorem frame720 : frames 720 = OppermannP2.CoupledLattice.Packed.Trace704To736.state720.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=16) entry704 Trace704To736.prefixTo720))

theorem frame724 : frames 724 = OppermannP2.CoupledLattice.Packed.Trace704To736.state724.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=20) entry704 Trace704To736.prefixTo724))

theorem frame728 : frames 728 = OppermannP2.CoupledLattice.Packed.Trace704To736.state728.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=24) entry704 Trace704To736.prefixTo728))

theorem frame732 : frames 732 = OppermannP2.CoupledLattice.Packed.Trace704To736.state732.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=704) (n:=28) entry704 Trace704To736.prefixTo732))

theorem frame736 : frames 736 = OppermannP2.CoupledLattice.Packed.Trace736To768.state736.frame :=
  congrArg State.frame (atStopped_eq entry736)

theorem frame740 : frames 740 = OppermannP2.CoupledLattice.Packed.Trace736To768.state740.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=4) entry736 Trace736To768.prefixTo740))

theorem frame744 : frames 744 = OppermannP2.CoupledLattice.Packed.Trace736To768.state744.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=8) entry736 Trace736To768.prefixTo744))

theorem frame748 : frames 748 = OppermannP2.CoupledLattice.Packed.Trace736To768.state748.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=12) entry736 Trace736To768.prefixTo748))

theorem frame752 : frames 752 = OppermannP2.CoupledLattice.Packed.Trace736To768.state752.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=16) entry736 Trace736To768.prefixTo752))

theorem frame756 : frames 756 = OppermannP2.CoupledLattice.Packed.Trace736To768.state756.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=20) entry736 Trace736To768.prefixTo756))

theorem frame760 : frames 760 = OppermannP2.CoupledLattice.Packed.Trace736To768.state760.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=24) entry736 Trace736To768.prefixTo760))

theorem frame764 : frames 764 = OppermannP2.CoupledLattice.Packed.Trace736To768.state764.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=736) (n:=28) entry736 Trace736To768.prefixTo764))

theorem frame768 : frames 768 = OppermannP2.CoupledLattice.Packed.Trace768To800.state768.frame :=
  congrArg State.frame (atStopped_eq entry768)

theorem frame772 : frames 772 = OppermannP2.CoupledLattice.Packed.Trace768To800.state772.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=4) entry768 Trace768To800.prefixTo772))

theorem frame776 : frames 776 = OppermannP2.CoupledLattice.Packed.Trace768To800.state776.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=8) entry768 Trace768To800.prefixTo776))

theorem frame780 : frames 780 = OppermannP2.CoupledLattice.Packed.Trace768To800.state780.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=12) entry768 Trace768To800.prefixTo780))

theorem frame784 : frames 784 = OppermannP2.CoupledLattice.Packed.Trace768To800.state784.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=16) entry768 Trace768To800.prefixTo784))

theorem frame788 : frames 788 = OppermannP2.CoupledLattice.Packed.Trace768To800.state788.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=20) entry768 Trace768To800.prefixTo788))

theorem frame792 : frames 792 = OppermannP2.CoupledLattice.Packed.Trace768To800.state792.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=24) entry768 Trace768To800.prefixTo792))

theorem frame796 : frames 796 = OppermannP2.CoupledLattice.Packed.Trace768To800.state796.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=768) (n:=28) entry768 Trace768To800.prefixTo796))

theorem frame800 : frames 800 = OppermannP2.CoupledLattice.Packed.Trace800To832.state800.frame :=
  congrArg State.frame (atStopped_eq entry800)

theorem frame804 : frames 804 = OppermannP2.CoupledLattice.Packed.Trace800To832.state804.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=4) entry800 Trace800To832.prefixTo804))

theorem frame808 : frames 808 = OppermannP2.CoupledLattice.Packed.Trace800To832.state808.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=8) entry800 Trace800To832.prefixTo808))

theorem frame812 : frames 812 = OppermannP2.CoupledLattice.Packed.Trace800To832.state812.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=12) entry800 Trace800To832.prefixTo812))

theorem frame816 : frames 816 = OppermannP2.CoupledLattice.Packed.Trace800To832.state816.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=16) entry800 Trace800To832.prefixTo816))

theorem frame820 : frames 820 = OppermannP2.CoupledLattice.Packed.Trace800To832.state820.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=20) entry800 Trace800To832.prefixTo820))

theorem frame824 : frames 824 = OppermannP2.CoupledLattice.Packed.Trace800To832.state824.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=24) entry800 Trace800To832.prefixTo824))

theorem frame828 : frames 828 = OppermannP2.CoupledLattice.Packed.Trace800To832.state828.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=800) (n:=28) entry800 Trace800To832.prefixTo828))

theorem frame832 : frames 832 = OppermannP2.CoupledLattice.Packed.Trace832To864.state832.frame :=
  congrArg State.frame (atStopped_eq entry832)

theorem frame836 : frames 836 = OppermannP2.CoupledLattice.Packed.Trace832To864.state836.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=4) entry832 Trace832To864.prefixTo836))

theorem frame840 : frames 840 = OppermannP2.CoupledLattice.Packed.Trace832To864.state840.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=8) entry832 Trace832To864.prefixTo840))

theorem frame844 : frames 844 = OppermannP2.CoupledLattice.Packed.Trace832To864.state844.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=12) entry832 Trace832To864.prefixTo844))

theorem frame848 : frames 848 = OppermannP2.CoupledLattice.Packed.Trace832To864.state848.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=16) entry832 Trace832To864.prefixTo848))

theorem frame852 : frames 852 = OppermannP2.CoupledLattice.Packed.Trace832To864.state852.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=20) entry832 Trace832To864.prefixTo852))

theorem frame856 : frames 856 = OppermannP2.CoupledLattice.Packed.Trace832To864.state856.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=24) entry832 Trace832To864.prefixTo856))

theorem frame860 : frames 860 = OppermannP2.CoupledLattice.Packed.Trace832To864.state860.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=832) (n:=28) entry832 Trace832To864.prefixTo860))

theorem frame864 : frames 864 = OppermannP2.CoupledLattice.Packed.Trace864To896.state864.frame :=
  congrArg State.frame (atStopped_eq entry864)

theorem frame868 : frames 868 = OppermannP2.CoupledLattice.Packed.Trace864To896.state868.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=4) entry864 Trace864To896.prefixTo868))

theorem frame872 : frames 872 = OppermannP2.CoupledLattice.Packed.Trace864To896.state872.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=8) entry864 Trace864To896.prefixTo872))

theorem frame876 : frames 876 = OppermannP2.CoupledLattice.Packed.Trace864To896.state876.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=12) entry864 Trace864To896.prefixTo876))

theorem frame880 : frames 880 = OppermannP2.CoupledLattice.Packed.Trace864To896.state880.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=16) entry864 Trace864To896.prefixTo880))

theorem frame884 : frames 884 = OppermannP2.CoupledLattice.Packed.Trace864To896.state884.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=20) entry864 Trace864To896.prefixTo884))

theorem frame888 : frames 888 = OppermannP2.CoupledLattice.Packed.Trace864To896.state888.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=24) entry864 Trace864To896.prefixTo888))

theorem frame892 : frames 892 = OppermannP2.CoupledLattice.Packed.Trace864To896.state892.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=864) (n:=28) entry864 Trace864To896.prefixTo892))

theorem frame896 : frames 896 = OppermannP2.CoupledLattice.Packed.Trace896To928.state896.frame :=
  congrArg State.frame (atStopped_eq entry896)

theorem frame900 : frames 900 = OppermannP2.CoupledLattice.Packed.Trace896To928.state900.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=4) entry896 Trace896To928.prefixTo900))

theorem frame904 : frames 904 = OppermannP2.CoupledLattice.Packed.Trace896To928.state904.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=8) entry896 Trace896To928.prefixTo904))

theorem frame908 : frames 908 = OppermannP2.CoupledLattice.Packed.Trace896To928.state908.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=12) entry896 Trace896To928.prefixTo908))

theorem frame912 : frames 912 = OppermannP2.CoupledLattice.Packed.Trace896To928.state912.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=16) entry896 Trace896To928.prefixTo912))

theorem frame916 : frames 916 = OppermannP2.CoupledLattice.Packed.Trace896To928.state916.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=20) entry896 Trace896To928.prefixTo916))

theorem frame920 : frames 920 = OppermannP2.CoupledLattice.Packed.Trace896To928.state920.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=24) entry896 Trace896To928.prefixTo920))

theorem frame924 : frames 924 = OppermannP2.CoupledLattice.Packed.Trace896To928.state924.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=896) (n:=28) entry896 Trace896To928.prefixTo924))

theorem frame928 : frames 928 = OppermannP2.CoupledLattice.Packed.Trace928To960.state928.frame :=
  congrArg State.frame (atStopped_eq entry928)

theorem frame932 : frames 932 = OppermannP2.CoupledLattice.Packed.Trace928To960.state932.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=4) entry928 Trace928To960.prefixTo932))

theorem frame936 : frames 936 = OppermannP2.CoupledLattice.Packed.Trace928To960.state936.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=8) entry928 Trace928To960.prefixTo936))

theorem frame940 : frames 940 = OppermannP2.CoupledLattice.Packed.Trace928To960.state940.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=12) entry928 Trace928To960.prefixTo940))

theorem frame944 : frames 944 = OppermannP2.CoupledLattice.Packed.Trace928To960.state944.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=16) entry928 Trace928To960.prefixTo944))

theorem frame948 : frames 948 = OppermannP2.CoupledLattice.Packed.Trace928To960.state948.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=20) entry928 Trace928To960.prefixTo948))

theorem frame952 : frames 952 = OppermannP2.CoupledLattice.Packed.Trace928To960.state952.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=24) entry928 Trace928To960.prefixTo952))

theorem frame956 : frames 956 = OppermannP2.CoupledLattice.Packed.Trace928To960.state956.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=928) (n:=28) entry928 Trace928To960.prefixTo956))

theorem frame960 : frames 960 = OppermannP2.CoupledLattice.Packed.Trace960To992.state960.frame :=
  congrArg State.frame (atStopped_eq entry960)

theorem frame964 : frames 964 = OppermannP2.CoupledLattice.Packed.Trace960To992.state964.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=4) entry960 Trace960To992.prefixTo964))

theorem frame968 : frames 968 = OppermannP2.CoupledLattice.Packed.Trace960To992.state968.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=8) entry960 Trace960To992.prefixTo968))

theorem frame972 : frames 972 = OppermannP2.CoupledLattice.Packed.Trace960To992.state972.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=12) entry960 Trace960To992.prefixTo972))

theorem frame976 : frames 976 = OppermannP2.CoupledLattice.Packed.Trace960To992.state976.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=16) entry960 Trace960To992.prefixTo976))

theorem frame980 : frames 980 = OppermannP2.CoupledLattice.Packed.Trace960To992.state980.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=20) entry960 Trace960To992.prefixTo980))

theorem frame984 : frames 984 = OppermannP2.CoupledLattice.Packed.Trace960To992.state984.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=24) entry960 Trace960To992.prefixTo984))

theorem frame988 : frames 988 = OppermannP2.CoupledLattice.Packed.Trace960To992.state988.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=960) (n:=28) entry960 Trace960To992.prefixTo988))

theorem frame992 : frames 992 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state992.frame :=
  congrArg State.frame (atStopped_eq entry992)

theorem frame996 : frames 996 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state996.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=4) entry992 Trace992To1024.prefixTo996))

theorem frame1000 : frames 1000 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state1000.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=8) entry992 Trace992To1024.prefixTo1000))

theorem frame1004 : frames 1004 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state1004.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=12) entry992 Trace992To1024.prefixTo1004))

theorem frame1008 : frames 1008 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state1008.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=16) entry992 Trace992To1024.prefixTo1008))

theorem frame1012 : frames 1012 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state1012.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=20) entry992 Trace992To1024.prefixTo1012))

theorem frame1016 : frames 1016 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state1016.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=24) entry992 Trace992To1024.prefixTo1016))

theorem frame1020 : frames 1020 = OppermannP2.CoupledLattice.Packed.Trace992To1024.state1020.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=992) (n:=28) entry992 Trace992To1024.prefixTo1020))

theorem frame1024 : frames 1024 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1024.frame :=
  congrArg State.frame (atStopped_eq entry1024)

theorem frame1028 : frames 1028 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1028.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=4) entry1024 Trace1024To1056.prefixTo1028))

theorem frame1032 : frames 1032 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1032.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=8) entry1024 Trace1024To1056.prefixTo1032))

theorem frame1036 : frames 1036 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1036.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=12) entry1024 Trace1024To1056.prefixTo1036))

theorem frame1040 : frames 1040 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1040.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=16) entry1024 Trace1024To1056.prefixTo1040))

theorem frame1044 : frames 1044 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1044.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=20) entry1024 Trace1024To1056.prefixTo1044))

theorem frame1048 : frames 1048 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1048.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=24) entry1024 Trace1024To1056.prefixTo1048))

theorem frame1052 : frames 1052 = OppermannP2.CoupledLattice.Packed.Trace1024To1056.state1052.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1024) (n:=28) entry1024 Trace1024To1056.prefixTo1052))

theorem frame1056 : frames 1056 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1056.frame :=
  congrArg State.frame (atStopped_eq entry1056)

theorem frame1060 : frames 1060 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1060.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=4) entry1056 Trace1056To1088.prefixTo1060))

theorem frame1064 : frames 1064 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1064.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=8) entry1056 Trace1056To1088.prefixTo1064))

theorem frame1068 : frames 1068 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1068.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=12) entry1056 Trace1056To1088.prefixTo1068))

theorem frame1072 : frames 1072 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1072.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=16) entry1056 Trace1056To1088.prefixTo1072))

theorem frame1076 : frames 1076 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1076.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=20) entry1056 Trace1056To1088.prefixTo1076))

theorem frame1080 : frames 1080 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1080.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=24) entry1056 Trace1056To1088.prefixTo1080))

theorem frame1084 : frames 1084 = OppermannP2.CoupledLattice.Packed.Trace1056To1088.state1084.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1056) (n:=28) entry1056 Trace1056To1088.prefixTo1084))

theorem frame1088 : frames 1088 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1088.frame :=
  congrArg State.frame (atStopped_eq entry1088)

theorem frame1092 : frames 1092 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1092.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=4) entry1088 Trace1088To1120.prefixTo1092))

theorem frame1096 : frames 1096 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1096.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=8) entry1088 Trace1088To1120.prefixTo1096))

theorem frame1100 : frames 1100 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1100.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=12) entry1088 Trace1088To1120.prefixTo1100))

theorem frame1104 : frames 1104 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1104.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=16) entry1088 Trace1088To1120.prefixTo1104))

theorem frame1108 : frames 1108 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1108.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=20) entry1088 Trace1088To1120.prefixTo1108))

theorem frame1112 : frames 1112 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1112.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=24) entry1088 Trace1088To1120.prefixTo1112))

theorem frame1116 : frames 1116 = OppermannP2.CoupledLattice.Packed.Trace1088To1120.state1116.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1088) (n:=28) entry1088 Trace1088To1120.prefixTo1116))

theorem frame1120 : frames 1120 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1120.frame :=
  congrArg State.frame (atStopped_eq entry1120)

theorem frame1124 : frames 1124 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1124.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=4) entry1120 Trace1120To1152.prefixTo1124))

theorem frame1128 : frames 1128 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1128.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=8) entry1120 Trace1120To1152.prefixTo1128))

theorem frame1132 : frames 1132 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1132.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=12) entry1120 Trace1120To1152.prefixTo1132))

theorem frame1136 : frames 1136 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1136.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=16) entry1120 Trace1120To1152.prefixTo1136))

theorem frame1140 : frames 1140 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1140.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=20) entry1120 Trace1120To1152.prefixTo1140))

theorem frame1144 : frames 1144 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1144.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=24) entry1120 Trace1120To1152.prefixTo1144))

theorem frame1148 : frames 1148 = OppermannP2.CoupledLattice.Packed.Trace1120To1152.state1148.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1120) (n:=28) entry1120 Trace1120To1152.prefixTo1148))

theorem frame1152 : frames 1152 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1152.frame :=
  congrArg State.frame (atStopped_eq entry1152)

theorem frame1156 : frames 1156 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1156.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=4) entry1152 Trace1152To1184.prefixTo1156))

theorem frame1160 : frames 1160 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1160.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=8) entry1152 Trace1152To1184.prefixTo1160))

theorem frame1164 : frames 1164 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1164.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=12) entry1152 Trace1152To1184.prefixTo1164))

theorem frame1168 : frames 1168 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1168.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=16) entry1152 Trace1152To1184.prefixTo1168))

theorem frame1172 : frames 1172 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1172.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=20) entry1152 Trace1152To1184.prefixTo1172))

theorem frame1176 : frames 1176 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1176.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=24) entry1152 Trace1152To1184.prefixTo1176))

theorem frame1180 : frames 1180 = OppermannP2.CoupledLattice.Packed.Trace1152To1184.state1180.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1152) (n:=28) entry1152 Trace1152To1184.prefixTo1180))

theorem frame1184 : frames 1184 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1184.frame :=
  congrArg State.frame (atStopped_eq entry1184)

theorem frame1188 : frames 1188 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1188.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=4) entry1184 Trace1184To1216.prefixTo1188))

theorem frame1192 : frames 1192 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1192.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=8) entry1184 Trace1184To1216.prefixTo1192))

theorem frame1196 : frames 1196 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1196.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=12) entry1184 Trace1184To1216.prefixTo1196))

theorem frame1200 : frames 1200 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1200.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=16) entry1184 Trace1184To1216.prefixTo1200))

theorem frame1204 : frames 1204 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1204.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=20) entry1184 Trace1184To1216.prefixTo1204))

theorem frame1208 : frames 1208 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1208.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=24) entry1184 Trace1184To1216.prefixTo1208))

theorem frame1212 : frames 1212 = OppermannP2.CoupledLattice.Packed.Trace1184To1216.state1212.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1184) (n:=28) entry1184 Trace1184To1216.prefixTo1212))

theorem frame1216 : frames 1216 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1216.frame :=
  congrArg State.frame (atStopped_eq entry1216)

theorem frame1220 : frames 1220 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1220.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=4) entry1216 Trace1216To1248.prefixTo1220))

theorem frame1224 : frames 1224 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1224.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=8) entry1216 Trace1216To1248.prefixTo1224))

theorem frame1228 : frames 1228 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1228.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=12) entry1216 Trace1216To1248.prefixTo1228))

theorem frame1232 : frames 1232 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1232.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=16) entry1216 Trace1216To1248.prefixTo1232))

theorem frame1236 : frames 1236 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1236.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=20) entry1216 Trace1216To1248.prefixTo1236))

theorem frame1240 : frames 1240 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1240.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=24) entry1216 Trace1216To1248.prefixTo1240))

theorem frame1244 : frames 1244 = OppermannP2.CoupledLattice.Packed.Trace1216To1248.state1244.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1216) (n:=28) entry1216 Trace1216To1248.prefixTo1244))

theorem frame1248 : frames 1248 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1248.frame :=
  congrArg State.frame (atStopped_eq entry1248)

theorem frame1252 : frames 1252 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1252.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=4) entry1248 Trace1248To1280.prefixTo1252))

theorem frame1256 : frames 1256 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1256.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=8) entry1248 Trace1248To1280.prefixTo1256))

theorem frame1260 : frames 1260 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1260.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=12) entry1248 Trace1248To1280.prefixTo1260))

theorem frame1264 : frames 1264 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1264.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=16) entry1248 Trace1248To1280.prefixTo1264))

theorem frame1268 : frames 1268 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1268.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=20) entry1248 Trace1248To1280.prefixTo1268))

theorem frame1272 : frames 1272 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1272.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=24) entry1248 Trace1248To1280.prefixTo1272))

theorem frame1276 : frames 1276 = OppermannP2.CoupledLattice.Packed.Trace1248To1280.state1276.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1248) (n:=28) entry1248 Trace1248To1280.prefixTo1276))

theorem frame1280 : frames 1280 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1280.frame :=
  congrArg State.frame (atStopped_eq entry1280)

theorem frame1284 : frames 1284 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1284.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=4) entry1280 Trace1280To1312.prefixTo1284))

theorem frame1288 : frames 1288 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1288.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=8) entry1280 Trace1280To1312.prefixTo1288))

theorem frame1292 : frames 1292 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1292.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=12) entry1280 Trace1280To1312.prefixTo1292))

theorem frame1296 : frames 1296 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1296.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=16) entry1280 Trace1280To1312.prefixTo1296))

theorem frame1300 : frames 1300 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1300.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=20) entry1280 Trace1280To1312.prefixTo1300))

theorem frame1304 : frames 1304 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1304.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=24) entry1280 Trace1280To1312.prefixTo1304))

theorem frame1308 : frames 1308 = OppermannP2.CoupledLattice.Packed.Trace1280To1312.state1308.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1280) (n:=28) entry1280 Trace1280To1312.prefixTo1308))

theorem frame1312 : frames 1312 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1312.frame :=
  congrArg State.frame (atStopped_eq entry1312)

theorem frame1316 : frames 1316 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1316.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=4) entry1312 Trace1312To1344.prefixTo1316))

theorem frame1320 : frames 1320 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1320.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=8) entry1312 Trace1312To1344.prefixTo1320))

theorem frame1324 : frames 1324 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1324.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=12) entry1312 Trace1312To1344.prefixTo1324))

theorem frame1328 : frames 1328 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1328.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=16) entry1312 Trace1312To1344.prefixTo1328))

theorem frame1332 : frames 1332 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1332.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=20) entry1312 Trace1312To1344.prefixTo1332))

theorem frame1336 : frames 1336 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1336.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=24) entry1312 Trace1312To1344.prefixTo1336))

theorem frame1340 : frames 1340 = OppermannP2.CoupledLattice.Packed.Trace1312To1344.state1340.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1312) (n:=28) entry1312 Trace1312To1344.prefixTo1340))

theorem frame1344 : frames 1344 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1344.frame :=
  congrArg State.frame (atStopped_eq entry1344)

theorem frame1348 : frames 1348 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1348.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=4) entry1344 Trace1344To1376.prefixTo1348))

theorem frame1352 : frames 1352 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1352.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=8) entry1344 Trace1344To1376.prefixTo1352))

theorem frame1356 : frames 1356 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1356.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=12) entry1344 Trace1344To1376.prefixTo1356))

theorem frame1360 : frames 1360 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1360.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=16) entry1344 Trace1344To1376.prefixTo1360))

theorem frame1364 : frames 1364 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1364.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=20) entry1344 Trace1344To1376.prefixTo1364))

theorem frame1368 : frames 1368 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1368.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=24) entry1344 Trace1344To1376.prefixTo1368))

theorem frame1372 : frames 1372 = OppermannP2.CoupledLattice.Packed.Trace1344To1376.state1372.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1344) (n:=28) entry1344 Trace1344To1376.prefixTo1372))

theorem frame1376 : frames 1376 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1376.frame :=
  congrArg State.frame (atStopped_eq entry1376)

theorem frame1380 : frames 1380 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1380.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=4) entry1376 Trace1376To1408.prefixTo1380))

theorem frame1384 : frames 1384 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1384.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=8) entry1376 Trace1376To1408.prefixTo1384))

theorem frame1388 : frames 1388 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1388.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=12) entry1376 Trace1376To1408.prefixTo1388))

theorem frame1392 : frames 1392 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1392.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=16) entry1376 Trace1376To1408.prefixTo1392))

theorem frame1396 : frames 1396 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1396.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=20) entry1376 Trace1376To1408.prefixTo1396))

theorem frame1400 : frames 1400 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1400.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=24) entry1376 Trace1376To1408.prefixTo1400))

theorem frame1404 : frames 1404 = OppermannP2.CoupledLattice.Packed.Trace1376To1408.state1404.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1376) (n:=28) entry1376 Trace1376To1408.prefixTo1404))

theorem frame1408 : frames 1408 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1408.frame :=
  congrArg State.frame (atStopped_eq entry1408)

theorem frame1412 : frames 1412 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1412.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=4) entry1408 Trace1408To1440.prefixTo1412))

theorem frame1416 : frames 1416 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1416.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=8) entry1408 Trace1408To1440.prefixTo1416))

theorem frame1420 : frames 1420 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1420.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=12) entry1408 Trace1408To1440.prefixTo1420))

theorem frame1424 : frames 1424 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1424.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=16) entry1408 Trace1408To1440.prefixTo1424))

theorem frame1428 : frames 1428 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1428.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=20) entry1408 Trace1408To1440.prefixTo1428))

theorem frame1432 : frames 1432 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1432.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=24) entry1408 Trace1408To1440.prefixTo1432))

theorem frame1436 : frames 1436 = OppermannP2.CoupledLattice.Packed.Trace1408To1440.state1436.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1408) (n:=28) entry1408 Trace1408To1440.prefixTo1436))

theorem frame1440 : frames 1440 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1440.frame :=
  congrArg State.frame (atStopped_eq entry1440)

theorem frame1444 : frames 1444 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1444.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=4) entry1440 Trace1440To1472.prefixTo1444))

theorem frame1448 : frames 1448 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1448.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=8) entry1440 Trace1440To1472.prefixTo1448))

theorem frame1452 : frames 1452 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1452.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=12) entry1440 Trace1440To1472.prefixTo1452))

theorem frame1456 : frames 1456 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1456.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=16) entry1440 Trace1440To1472.prefixTo1456))

theorem frame1460 : frames 1460 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1460.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=20) entry1440 Trace1440To1472.prefixTo1460))

theorem frame1464 : frames 1464 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1464.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=24) entry1440 Trace1440To1472.prefixTo1464))

theorem frame1468 : frames 1468 = OppermannP2.CoupledLattice.Packed.Trace1440To1472.state1468.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1440) (n:=28) entry1440 Trace1440To1472.prefixTo1468))

theorem frame1472 : frames 1472 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1472.frame :=
  congrArg State.frame (atStopped_eq entry1472)

theorem frame1476 : frames 1476 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1476.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=4) entry1472 Trace1472To1504.prefixTo1476))

theorem frame1480 : frames 1480 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1480.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=8) entry1472 Trace1472To1504.prefixTo1480))

theorem frame1484 : frames 1484 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1484.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=12) entry1472 Trace1472To1504.prefixTo1484))

theorem frame1488 : frames 1488 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1488.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=16) entry1472 Trace1472To1504.prefixTo1488))

theorem frame1492 : frames 1492 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1492.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=20) entry1472 Trace1472To1504.prefixTo1492))

theorem frame1496 : frames 1496 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1496.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=24) entry1472 Trace1472To1504.prefixTo1496))

theorem frame1500 : frames 1500 = OppermannP2.CoupledLattice.Packed.Trace1472To1504.state1500.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1472) (n:=28) entry1472 Trace1472To1504.prefixTo1500))

theorem frame1504 : frames 1504 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1504.frame :=
  congrArg State.frame (atStopped_eq entry1504)

theorem frame1508 : frames 1508 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1508.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=4) entry1504 Trace1504To1536.prefixTo1508))

theorem frame1512 : frames 1512 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1512.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=8) entry1504 Trace1504To1536.prefixTo1512))

theorem frame1516 : frames 1516 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1516.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=12) entry1504 Trace1504To1536.prefixTo1516))

theorem frame1520 : frames 1520 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1520.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=16) entry1504 Trace1504To1536.prefixTo1520))

theorem frame1524 : frames 1524 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1524.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=20) entry1504 Trace1504To1536.prefixTo1524))

theorem frame1528 : frames 1528 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1528.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=24) entry1504 Trace1504To1536.prefixTo1528))

theorem frame1532 : frames 1532 = OppermannP2.CoupledLattice.Packed.Trace1504To1536.state1532.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1504) (n:=28) entry1504 Trace1504To1536.prefixTo1532))

theorem frame1536 : frames 1536 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1536.frame :=
  congrArg State.frame (atStopped_eq entry1536)

theorem frame1540 : frames 1540 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1540.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=4) entry1536 Trace1536To1568.prefixTo1540))

theorem frame1544 : frames 1544 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1544.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=8) entry1536 Trace1536To1568.prefixTo1544))

theorem frame1548 : frames 1548 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1548.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=12) entry1536 Trace1536To1568.prefixTo1548))

theorem frame1552 : frames 1552 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1552.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=16) entry1536 Trace1536To1568.prefixTo1552))

theorem frame1556 : frames 1556 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1556.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=20) entry1536 Trace1536To1568.prefixTo1556))

theorem frame1560 : frames 1560 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1560.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=24) entry1536 Trace1536To1568.prefixTo1560))

theorem frame1564 : frames 1564 = OppermannP2.CoupledLattice.Packed.Trace1536To1568.state1564.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1536) (n:=28) entry1536 Trace1536To1568.prefixTo1564))

theorem frame1568 : frames 1568 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1568.frame :=
  congrArg State.frame (atStopped_eq entry1568)

theorem frame1572 : frames 1572 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1572.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=4) entry1568 Trace1568To1600.prefixTo1572))

theorem frame1576 : frames 1576 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1576.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=8) entry1568 Trace1568To1600.prefixTo1576))

theorem frame1580 : frames 1580 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1580.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=12) entry1568 Trace1568To1600.prefixTo1580))

theorem frame1584 : frames 1584 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1584.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=16) entry1568 Trace1568To1600.prefixTo1584))

theorem frame1588 : frames 1588 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1588.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=20) entry1568 Trace1568To1600.prefixTo1588))

theorem frame1592 : frames 1592 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1592.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=24) entry1568 Trace1568To1600.prefixTo1592))

theorem frame1596 : frames 1596 = OppermannP2.CoupledLattice.Packed.Trace1568To1600.state1596.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1568) (n:=28) entry1568 Trace1568To1600.prefixTo1596))

theorem frame1600 : frames 1600 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1600.frame :=
  congrArg State.frame (atStopped_eq entry1600)

theorem frame1604 : frames 1604 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1604.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=4) entry1600 Trace1600To1632.prefixTo1604))

theorem frame1608 : frames 1608 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1608.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=8) entry1600 Trace1600To1632.prefixTo1608))

theorem frame1612 : frames 1612 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1612.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=12) entry1600 Trace1600To1632.prefixTo1612))

theorem frame1616 : frames 1616 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1616.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=16) entry1600 Trace1600To1632.prefixTo1616))

theorem frame1620 : frames 1620 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1620.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=20) entry1600 Trace1600To1632.prefixTo1620))

theorem frame1624 : frames 1624 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1624.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=24) entry1600 Trace1600To1632.prefixTo1624))

theorem frame1628 : frames 1628 = OppermannP2.CoupledLattice.Packed.Trace1600To1632.state1628.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1600) (n:=28) entry1600 Trace1600To1632.prefixTo1628))

theorem frame1632 : frames 1632 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1632.frame :=
  congrArg State.frame (atStopped_eq entry1632)

theorem frame1636 : frames 1636 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1636.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=4) entry1632 Trace1632To1664.prefixTo1636))

theorem frame1640 : frames 1640 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1640.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=8) entry1632 Trace1632To1664.prefixTo1640))

theorem frame1644 : frames 1644 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1644.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=12) entry1632 Trace1632To1664.prefixTo1644))

theorem frame1648 : frames 1648 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1648.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=16) entry1632 Trace1632To1664.prefixTo1648))

theorem frame1652 : frames 1652 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1652.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=20) entry1632 Trace1632To1664.prefixTo1652))

theorem frame1656 : frames 1656 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1656.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=24) entry1632 Trace1632To1664.prefixTo1656))

theorem frame1660 : frames 1660 = OppermannP2.CoupledLattice.Packed.Trace1632To1664.state1660.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1632) (n:=28) entry1632 Trace1632To1664.prefixTo1660))

theorem frame1664 : frames 1664 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1664.frame :=
  congrArg State.frame (atStopped_eq entry1664)

theorem frame1668 : frames 1668 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1668.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=4) entry1664 Trace1664To1696.prefixTo1668))

theorem frame1672 : frames 1672 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1672.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=8) entry1664 Trace1664To1696.prefixTo1672))

theorem frame1676 : frames 1676 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1676.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=12) entry1664 Trace1664To1696.prefixTo1676))

theorem frame1680 : frames 1680 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1680.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=16) entry1664 Trace1664To1696.prefixTo1680))

theorem frame1684 : frames 1684 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1684.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=20) entry1664 Trace1664To1696.prefixTo1684))

theorem frame1688 : frames 1688 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1688.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=24) entry1664 Trace1664To1696.prefixTo1688))

theorem frame1692 : frames 1692 = OppermannP2.CoupledLattice.Packed.Trace1664To1696.state1692.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1664) (n:=28) entry1664 Trace1664To1696.prefixTo1692))

theorem frame1696 : frames 1696 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1696.frame :=
  congrArg State.frame (atStopped_eq entry1696)

theorem frame1700 : frames 1700 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1700.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=4) entry1696 Trace1696To1728.prefixTo1700))

theorem frame1704 : frames 1704 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1704.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=8) entry1696 Trace1696To1728.prefixTo1704))

theorem frame1708 : frames 1708 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1708.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=12) entry1696 Trace1696To1728.prefixTo1708))

theorem frame1712 : frames 1712 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1712.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=16) entry1696 Trace1696To1728.prefixTo1712))

theorem frame1716 : frames 1716 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1716.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=20) entry1696 Trace1696To1728.prefixTo1716))

theorem frame1720 : frames 1720 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1720.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=24) entry1696 Trace1696To1728.prefixTo1720))

theorem frame1724 : frames 1724 = OppermannP2.CoupledLattice.Packed.Trace1696To1728.state1724.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1696) (n:=28) entry1696 Trace1696To1728.prefixTo1724))

theorem frame1728 : frames 1728 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1728.frame :=
  congrArg State.frame (atStopped_eq entry1728)

theorem frame1732 : frames 1732 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1732.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=4) entry1728 Trace1728To1760.prefixTo1732))

theorem frame1736 : frames 1736 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1736.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=8) entry1728 Trace1728To1760.prefixTo1736))

theorem frame1740 : frames 1740 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1740.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=12) entry1728 Trace1728To1760.prefixTo1740))

theorem frame1744 : frames 1744 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1744.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=16) entry1728 Trace1728To1760.prefixTo1744))

theorem frame1748 : frames 1748 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1748.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=20) entry1728 Trace1728To1760.prefixTo1748))

theorem frame1752 : frames 1752 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1752.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=24) entry1728 Trace1728To1760.prefixTo1752))

theorem frame1756 : frames 1756 = OppermannP2.CoupledLattice.Packed.Trace1728To1760.state1756.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1728) (n:=28) entry1728 Trace1728To1760.prefixTo1756))

theorem frame1760 : frames 1760 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1760.frame :=
  congrArg State.frame (atStopped_eq entry1760)

theorem frame1764 : frames 1764 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1764.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=4) entry1760 Trace1760To1792.prefixTo1764))

theorem frame1768 : frames 1768 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1768.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=8) entry1760 Trace1760To1792.prefixTo1768))

theorem frame1772 : frames 1772 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1772.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=12) entry1760 Trace1760To1792.prefixTo1772))

theorem frame1776 : frames 1776 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1776.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=16) entry1760 Trace1760To1792.prefixTo1776))

theorem frame1780 : frames 1780 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1780.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=20) entry1760 Trace1760To1792.prefixTo1780))

theorem frame1784 : frames 1784 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1784.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=24) entry1760 Trace1760To1792.prefixTo1784))

theorem frame1788 : frames 1788 = OppermannP2.CoupledLattice.Packed.Trace1760To1792.state1788.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1760) (n:=28) entry1760 Trace1760To1792.prefixTo1788))

theorem frame1792 : frames 1792 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1792.frame :=
  congrArg State.frame (atStopped_eq entry1792)

theorem frame1796 : frames 1796 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1796.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=4) entry1792 Trace1792To1824.prefixTo1796))

theorem frame1800 : frames 1800 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1800.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=8) entry1792 Trace1792To1824.prefixTo1800))

theorem frame1804 : frames 1804 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1804.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=12) entry1792 Trace1792To1824.prefixTo1804))

theorem frame1808 : frames 1808 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1808.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=16) entry1792 Trace1792To1824.prefixTo1808))

theorem frame1812 : frames 1812 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1812.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=20) entry1792 Trace1792To1824.prefixTo1812))

theorem frame1816 : frames 1816 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1816.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=24) entry1792 Trace1792To1824.prefixTo1816))

theorem frame1820 : frames 1820 = OppermannP2.CoupledLattice.Packed.Trace1792To1824.state1820.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1792) (n:=28) entry1792 Trace1792To1824.prefixTo1820))

theorem frame1824 : frames 1824 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1824.frame :=
  congrArg State.frame (atStopped_eq entry1824)

theorem frame1828 : frames 1828 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1828.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=4) entry1824 Trace1824To1856.prefixTo1828))

theorem frame1832 : frames 1832 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1832.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=8) entry1824 Trace1824To1856.prefixTo1832))

theorem frame1836 : frames 1836 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1836.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=12) entry1824 Trace1824To1856.prefixTo1836))

theorem frame1840 : frames 1840 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1840.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=16) entry1824 Trace1824To1856.prefixTo1840))

theorem frame1844 : frames 1844 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1844.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=20) entry1824 Trace1824To1856.prefixTo1844))

theorem frame1848 : frames 1848 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1848.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=24) entry1824 Trace1824To1856.prefixTo1848))

theorem frame1852 : frames 1852 = OppermannP2.CoupledLattice.Packed.Trace1824To1856.state1852.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1824) (n:=28) entry1824 Trace1824To1856.prefixTo1852))

theorem frame1856 : frames 1856 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1856.frame :=
  congrArg State.frame (atStopped_eq entry1856)

theorem frame1860 : frames 1860 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1860.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=4) entry1856 Trace1856To1888.prefixTo1860))

theorem frame1864 : frames 1864 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1864.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=8) entry1856 Trace1856To1888.prefixTo1864))

theorem frame1868 : frames 1868 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1868.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=12) entry1856 Trace1856To1888.prefixTo1868))

theorem frame1872 : frames 1872 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1872.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=16) entry1856 Trace1856To1888.prefixTo1872))

theorem frame1876 : frames 1876 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1876.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=20) entry1856 Trace1856To1888.prefixTo1876))

theorem frame1880 : frames 1880 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1880.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=24) entry1856 Trace1856To1888.prefixTo1880))

theorem frame1884 : frames 1884 = OppermannP2.CoupledLattice.Packed.Trace1856To1888.state1884.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1856) (n:=28) entry1856 Trace1856To1888.prefixTo1884))

theorem frame1888 : frames 1888 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1888.frame :=
  congrArg State.frame (atStopped_eq entry1888)

theorem frame1892 : frames 1892 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1892.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=4) entry1888 Trace1888To1920.prefixTo1892))

theorem frame1896 : frames 1896 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1896.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=8) entry1888 Trace1888To1920.prefixTo1896))

theorem frame1900 : frames 1900 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1900.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=12) entry1888 Trace1888To1920.prefixTo1900))

theorem frame1904 : frames 1904 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1904.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=16) entry1888 Trace1888To1920.prefixTo1904))

theorem frame1908 : frames 1908 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1908.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=20) entry1888 Trace1888To1920.prefixTo1908))

theorem frame1912 : frames 1912 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1912.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=24) entry1888 Trace1888To1920.prefixTo1912))

theorem frame1916 : frames 1916 = OppermannP2.CoupledLattice.Packed.Trace1888To1920.state1916.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1888) (n:=28) entry1888 Trace1888To1920.prefixTo1916))

theorem frame1920 : frames 1920 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1920.frame :=
  congrArg State.frame (atStopped_eq entry1920)

theorem frame1924 : frames 1924 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1924.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=4) entry1920 Trace1920To1952.prefixTo1924))

theorem frame1928 : frames 1928 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1928.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=8) entry1920 Trace1920To1952.prefixTo1928))

theorem frame1932 : frames 1932 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1932.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=12) entry1920 Trace1920To1952.prefixTo1932))

theorem frame1936 : frames 1936 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1936.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=16) entry1920 Trace1920To1952.prefixTo1936))

theorem frame1940 : frames 1940 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1940.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=20) entry1920 Trace1920To1952.prefixTo1940))

theorem frame1944 : frames 1944 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1944.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=24) entry1920 Trace1920To1952.prefixTo1944))

theorem frame1948 : frames 1948 = OppermannP2.CoupledLattice.Packed.Trace1920To1952.state1948.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1920) (n:=28) entry1920 Trace1920To1952.prefixTo1948))

theorem frame1952 : frames 1952 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1952.frame :=
  congrArg State.frame (atStopped_eq entry1952)

theorem frame1956 : frames 1956 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1956.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=4) entry1952 Trace1952To1984.prefixTo1956))

theorem frame1960 : frames 1960 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1960.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=8) entry1952 Trace1952To1984.prefixTo1960))

theorem frame1964 : frames 1964 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1964.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=12) entry1952 Trace1952To1984.prefixTo1964))

theorem frame1968 : frames 1968 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1968.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=16) entry1952 Trace1952To1984.prefixTo1968))

theorem frame1972 : frames 1972 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1972.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=20) entry1952 Trace1952To1984.prefixTo1972))

theorem frame1976 : frames 1976 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1976.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=24) entry1952 Trace1952To1984.prefixTo1976))

theorem frame1980 : frames 1980 = OppermannP2.CoupledLattice.Packed.Trace1952To1984.state1980.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1952) (n:=28) entry1952 Trace1952To1984.prefixTo1980))

theorem frame1984 : frames 1984 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state1984.frame :=
  congrArg State.frame (atStopped_eq entry1984)

theorem frame1988 : frames 1988 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state1988.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=4) entry1984 Trace1984To2016.prefixTo1988))

theorem frame1992 : frames 1992 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state1992.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=8) entry1984 Trace1984To2016.prefixTo1992))

theorem frame1996 : frames 1996 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state1996.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=12) entry1984 Trace1984To2016.prefixTo1996))

theorem frame2000 : frames 2000 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state2000.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=16) entry1984 Trace1984To2016.prefixTo2000))

theorem frame2004 : frames 2004 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state2004.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=20) entry1984 Trace1984To2016.prefixTo2004))

theorem frame2008 : frames 2008 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state2008.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=24) entry1984 Trace1984To2016.prefixTo2008))

theorem frame2012 : frames 2012 = OppermannP2.CoupledLattice.Packed.Trace1984To2016.state2012.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=1984) (n:=28) entry1984 Trace1984To2016.prefixTo2012))

theorem frame2016 : frames 2016 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2016.frame :=
  congrArg State.frame (atStopped_eq entry2016)

theorem frame2020 : frames 2020 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2020.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=4) entry2016 Trace2016To2048.prefixTo2020))

theorem frame2024 : frames 2024 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2024.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=8) entry2016 Trace2016To2048.prefixTo2024))

theorem frame2028 : frames 2028 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2028.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=12) entry2016 Trace2016To2048.prefixTo2028))

theorem frame2032 : frames 2032 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2032.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=16) entry2016 Trace2016To2048.prefixTo2032))

theorem frame2036 : frames 2036 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2036.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=20) entry2016 Trace2016To2048.prefixTo2036))

theorem frame2040 : frames 2040 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2040.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=24) entry2016 Trace2016To2048.prefixTo2040))

theorem frame2044 : frames 2044 = OppermannP2.CoupledLattice.Packed.Trace2016To2048.state2044.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2016) (n:=28) entry2016 Trace2016To2048.prefixTo2044))

theorem frame2048 : frames 2048 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2048.frame :=
  congrArg State.frame (atStopped_eq entry2048)

theorem frame2052 : frames 2052 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2052.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=4) entry2048 Trace2048To2080.prefixTo2052))

theorem frame2056 : frames 2056 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2056.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=8) entry2048 Trace2048To2080.prefixTo2056))

theorem frame2060 : frames 2060 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2060.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=12) entry2048 Trace2048To2080.prefixTo2060))

theorem frame2064 : frames 2064 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2064.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=16) entry2048 Trace2048To2080.prefixTo2064))

theorem frame2068 : frames 2068 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2068.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=20) entry2048 Trace2048To2080.prefixTo2068))

theorem frame2072 : frames 2072 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2072.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=24) entry2048 Trace2048To2080.prefixTo2072))

theorem frame2076 : frames 2076 = OppermannP2.CoupledLattice.Packed.Trace2048To2080.state2076.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2048) (n:=28) entry2048 Trace2048To2080.prefixTo2076))

theorem frame2080 : frames 2080 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2080.frame :=
  congrArg State.frame (atStopped_eq entry2080)

theorem frame2084 : frames 2084 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2084.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=4) entry2080 Trace2080To2112.prefixTo2084))

theorem frame2088 : frames 2088 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2088.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=8) entry2080 Trace2080To2112.prefixTo2088))

theorem frame2092 : frames 2092 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2092.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=12) entry2080 Trace2080To2112.prefixTo2092))

theorem frame2096 : frames 2096 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2096.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=16) entry2080 Trace2080To2112.prefixTo2096))

theorem frame2100 : frames 2100 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2100.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=20) entry2080 Trace2080To2112.prefixTo2100))

theorem frame2104 : frames 2104 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2104.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=24) entry2080 Trace2080To2112.prefixTo2104))

theorem frame2108 : frames 2108 = OppermannP2.CoupledLattice.Packed.Trace2080To2112.state2108.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2080) (n:=28) entry2080 Trace2080To2112.prefixTo2108))

theorem frame2112 : frames 2112 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2112.frame :=
  congrArg State.frame (atStopped_eq entry2112)

theorem frame2116 : frames 2116 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2116.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=4) entry2112 Trace2112To2144.prefixTo2116))

theorem frame2120 : frames 2120 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2120.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=8) entry2112 Trace2112To2144.prefixTo2120))

theorem frame2124 : frames 2124 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2124.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=12) entry2112 Trace2112To2144.prefixTo2124))

theorem frame2128 : frames 2128 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2128.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=16) entry2112 Trace2112To2144.prefixTo2128))

theorem frame2132 : frames 2132 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2132.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=20) entry2112 Trace2112To2144.prefixTo2132))

theorem frame2136 : frames 2136 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2136.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=24) entry2112 Trace2112To2144.prefixTo2136))

theorem frame2140 : frames 2140 = OppermannP2.CoupledLattice.Packed.Trace2112To2144.state2140.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2112) (n:=28) entry2112 Trace2112To2144.prefixTo2140))

theorem frame2144 : frames 2144 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2144.frame :=
  congrArg State.frame (atStopped_eq entry2144)

theorem frame2148 : frames 2148 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2148.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=4) entry2144 Trace2144To2176.prefixTo2148))

theorem frame2152 : frames 2152 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2152.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=8) entry2144 Trace2144To2176.prefixTo2152))

theorem frame2156 : frames 2156 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2156.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=12) entry2144 Trace2144To2176.prefixTo2156))

theorem frame2160 : frames 2160 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2160.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=16) entry2144 Trace2144To2176.prefixTo2160))

theorem frame2164 : frames 2164 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2164.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=20) entry2144 Trace2144To2176.prefixTo2164))

theorem frame2168 : frames 2168 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2168.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=24) entry2144 Trace2144To2176.prefixTo2168))

theorem frame2172 : frames 2172 = OppermannP2.CoupledLattice.Packed.Trace2144To2176.state2172.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2144) (n:=28) entry2144 Trace2144To2176.prefixTo2172))

theorem frame2176 : frames 2176 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2176.frame :=
  congrArg State.frame (atStopped_eq entry2176)

theorem frame2180 : frames 2180 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2180.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=4) entry2176 Trace2176To2208.prefixTo2180))

theorem frame2184 : frames 2184 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2184.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=8) entry2176 Trace2176To2208.prefixTo2184))

theorem frame2188 : frames 2188 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2188.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=12) entry2176 Trace2176To2208.prefixTo2188))

theorem frame2192 : frames 2192 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2192.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=16) entry2176 Trace2176To2208.prefixTo2192))

theorem frame2196 : frames 2196 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2196.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=20) entry2176 Trace2176To2208.prefixTo2196))

theorem frame2200 : frames 2200 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2200.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=24) entry2176 Trace2176To2208.prefixTo2200))

theorem frame2204 : frames 2204 = OppermannP2.CoupledLattice.Packed.Trace2176To2208.state2204.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2176) (n:=28) entry2176 Trace2176To2208.prefixTo2204))

theorem frame2208 : frames 2208 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2208.frame :=
  congrArg State.frame (atStopped_eq entry2208)

theorem frame2212 : frames 2212 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2212.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=4) entry2208 Trace2208To2240.prefixTo2212))

theorem frame2216 : frames 2216 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2216.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=8) entry2208 Trace2208To2240.prefixTo2216))

theorem frame2220 : frames 2220 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2220.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=12) entry2208 Trace2208To2240.prefixTo2220))

theorem frame2224 : frames 2224 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2224.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=16) entry2208 Trace2208To2240.prefixTo2224))

theorem frame2228 : frames 2228 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2228.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=20) entry2208 Trace2208To2240.prefixTo2228))

theorem frame2232 : frames 2232 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2232.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=24) entry2208 Trace2208To2240.prefixTo2232))

theorem frame2236 : frames 2236 = OppermannP2.CoupledLattice.Packed.Trace2208To2240.state2236.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2208) (n:=28) entry2208 Trace2208To2240.prefixTo2236))

theorem frame2240 : frames 2240 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2240.frame :=
  congrArg State.frame (atStopped_eq entry2240)

theorem frame2244 : frames 2244 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2244.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=4) entry2240 Trace2240To2272.prefixTo2244))

theorem frame2248 : frames 2248 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2248.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=8) entry2240 Trace2240To2272.prefixTo2248))

theorem frame2252 : frames 2252 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2252.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=12) entry2240 Trace2240To2272.prefixTo2252))

theorem frame2256 : frames 2256 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2256.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=16) entry2240 Trace2240To2272.prefixTo2256))

theorem frame2260 : frames 2260 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2260.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=20) entry2240 Trace2240To2272.prefixTo2260))

theorem frame2264 : frames 2264 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2264.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=24) entry2240 Trace2240To2272.prefixTo2264))

theorem frame2268 : frames 2268 = OppermannP2.CoupledLattice.Packed.Trace2240To2272.state2268.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2240) (n:=28) entry2240 Trace2240To2272.prefixTo2268))

theorem frame2272 : frames 2272 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2272.frame :=
  congrArg State.frame (atStopped_eq entry2272)

theorem frame2276 : frames 2276 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2276.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=4) entry2272 Trace2272To2304.prefixTo2276))

theorem frame2280 : frames 2280 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2280.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=8) entry2272 Trace2272To2304.prefixTo2280))

theorem frame2284 : frames 2284 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2284.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=12) entry2272 Trace2272To2304.prefixTo2284))

theorem frame2288 : frames 2288 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2288.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=16) entry2272 Trace2272To2304.prefixTo2288))

theorem frame2292 : frames 2292 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2292.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=20) entry2272 Trace2272To2304.prefixTo2292))

theorem frame2296 : frames 2296 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2296.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=24) entry2272 Trace2272To2304.prefixTo2296))

theorem frame2300 : frames 2300 = OppermannP2.CoupledLattice.Packed.Trace2272To2304.state2300.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2272) (n:=28) entry2272 Trace2272To2304.prefixTo2300))

theorem frame2304 : frames 2304 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2304.frame :=
  congrArg State.frame (atStopped_eq entry2304)

theorem frame2308 : frames 2308 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2308.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=4) entry2304 Trace2304To2336.prefixTo2308))

theorem frame2312 : frames 2312 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2312.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=8) entry2304 Trace2304To2336.prefixTo2312))

theorem frame2316 : frames 2316 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2316.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=12) entry2304 Trace2304To2336.prefixTo2316))

theorem frame2320 : frames 2320 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2320.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=16) entry2304 Trace2304To2336.prefixTo2320))

theorem frame2324 : frames 2324 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2324.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=20) entry2304 Trace2304To2336.prefixTo2324))

theorem frame2328 : frames 2328 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2328.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=24) entry2304 Trace2304To2336.prefixTo2328))

theorem frame2332 : frames 2332 = OppermannP2.CoupledLattice.Packed.Trace2304To2336.state2332.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2304) (n:=28) entry2304 Trace2304To2336.prefixTo2332))

theorem frame2336 : frames 2336 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2336.frame :=
  congrArg State.frame (atStopped_eq entry2336)

theorem frame2340 : frames 2340 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2340.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=4) entry2336 Trace2336To2368.prefixTo2340))

theorem frame2344 : frames 2344 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2344.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=8) entry2336 Trace2336To2368.prefixTo2344))

theorem frame2348 : frames 2348 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2348.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=12) entry2336 Trace2336To2368.prefixTo2348))

theorem frame2352 : frames 2352 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2352.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=16) entry2336 Trace2336To2368.prefixTo2352))

theorem frame2356 : frames 2356 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2356.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=20) entry2336 Trace2336To2368.prefixTo2356))

theorem frame2360 : frames 2360 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2360.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=24) entry2336 Trace2336To2368.prefixTo2360))

theorem frame2364 : frames 2364 = OppermannP2.CoupledLattice.Packed.Trace2336To2368.state2364.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2336) (n:=28) entry2336 Trace2336To2368.prefixTo2364))

theorem frame2368 : frames 2368 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2368.frame :=
  congrArg State.frame (atStopped_eq entry2368)

theorem frame2372 : frames 2372 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2372.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=4) entry2368 Trace2368To2400.prefixTo2372))

theorem frame2376 : frames 2376 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2376.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=8) entry2368 Trace2368To2400.prefixTo2376))

theorem frame2380 : frames 2380 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2380.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=12) entry2368 Trace2368To2400.prefixTo2380))

theorem frame2384 : frames 2384 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2384.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=16) entry2368 Trace2368To2400.prefixTo2384))

theorem frame2388 : frames 2388 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2388.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=20) entry2368 Trace2368To2400.prefixTo2388))

theorem frame2392 : frames 2392 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2392.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=24) entry2368 Trace2368To2400.prefixTo2392))

theorem frame2396 : frames 2396 = OppermannP2.CoupledLattice.Packed.Trace2368To2400.state2396.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2368) (n:=28) entry2368 Trace2368To2400.prefixTo2396))

theorem frame2400 : frames 2400 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2400.frame :=
  congrArg State.frame (atStopped_eq entry2400)

theorem frame2404 : frames 2404 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2404.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=4) entry2400 Trace2400To2432.prefixTo2404))

theorem frame2408 : frames 2408 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2408.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=8) entry2400 Trace2400To2432.prefixTo2408))

theorem frame2412 : frames 2412 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2412.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=12) entry2400 Trace2400To2432.prefixTo2412))

theorem frame2416 : frames 2416 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2416.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=16) entry2400 Trace2400To2432.prefixTo2416))

theorem frame2420 : frames 2420 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2420.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=20) entry2400 Trace2400To2432.prefixTo2420))

theorem frame2424 : frames 2424 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2424.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=24) entry2400 Trace2400To2432.prefixTo2424))

theorem frame2428 : frames 2428 = OppermannP2.CoupledLattice.Packed.Trace2400To2432.state2428.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2400) (n:=28) entry2400 Trace2400To2432.prefixTo2428))

theorem frame2432 : frames 2432 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2432.frame :=
  congrArg State.frame (atStopped_eq entry2432)

theorem frame2436 : frames 2436 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2436.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=4) entry2432 Trace2432To2464.prefixTo2436))

theorem frame2440 : frames 2440 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2440.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=8) entry2432 Trace2432To2464.prefixTo2440))

theorem frame2444 : frames 2444 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2444.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=12) entry2432 Trace2432To2464.prefixTo2444))

theorem frame2448 : frames 2448 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2448.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=16) entry2432 Trace2432To2464.prefixTo2448))

theorem frame2452 : frames 2452 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2452.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=20) entry2432 Trace2432To2464.prefixTo2452))

theorem frame2456 : frames 2456 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2456.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=24) entry2432 Trace2432To2464.prefixTo2456))

theorem frame2460 : frames 2460 = OppermannP2.CoupledLattice.Packed.Trace2432To2464.state2460.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2432) (n:=28) entry2432 Trace2432To2464.prefixTo2460))

theorem frame2464 : frames 2464 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2464.frame :=
  congrArg State.frame (atStopped_eq entry2464)

theorem frame2468 : frames 2468 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2468.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=4) entry2464 Trace2464To2496.prefixTo2468))

theorem frame2472 : frames 2472 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2472.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=8) entry2464 Trace2464To2496.prefixTo2472))

theorem frame2476 : frames 2476 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2476.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=12) entry2464 Trace2464To2496.prefixTo2476))

theorem frame2480 : frames 2480 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2480.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=16) entry2464 Trace2464To2496.prefixTo2480))

theorem frame2484 : frames 2484 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2484.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=20) entry2464 Trace2464To2496.prefixTo2484))

theorem frame2488 : frames 2488 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2488.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=24) entry2464 Trace2464To2496.prefixTo2488))

theorem frame2492 : frames 2492 = OppermannP2.CoupledLattice.Packed.Trace2464To2496.state2492.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2464) (n:=28) entry2464 Trace2464To2496.prefixTo2492))

theorem frame2496 : frames 2496 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2496.frame :=
  congrArg State.frame (atStopped_eq entry2496)

theorem frame2500 : frames 2500 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2500.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=4) entry2496 Trace2496To2528.prefixTo2500))

theorem frame2504 : frames 2504 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2504.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=8) entry2496 Trace2496To2528.prefixTo2504))

theorem frame2508 : frames 2508 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2508.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=12) entry2496 Trace2496To2528.prefixTo2508))

theorem frame2512 : frames 2512 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2512.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=16) entry2496 Trace2496To2528.prefixTo2512))

theorem frame2516 : frames 2516 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2516.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=20) entry2496 Trace2496To2528.prefixTo2516))

theorem frame2520 : frames 2520 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2520.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=24) entry2496 Trace2496To2528.prefixTo2520))

theorem frame2524 : frames 2524 = OppermannP2.CoupledLattice.Packed.Trace2496To2528.state2524.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2496) (n:=28) entry2496 Trace2496To2528.prefixTo2524))

theorem frame2528 : frames 2528 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2528.frame :=
  congrArg State.frame (atStopped_eq entry2528)

theorem frame2532 : frames 2532 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2532.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=4) entry2528 Trace2528To2560.prefixTo2532))

theorem frame2536 : frames 2536 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2536.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=8) entry2528 Trace2528To2560.prefixTo2536))

theorem frame2540 : frames 2540 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2540.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=12) entry2528 Trace2528To2560.prefixTo2540))

theorem frame2544 : frames 2544 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2544.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=16) entry2528 Trace2528To2560.prefixTo2544))

theorem frame2548 : frames 2548 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2548.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=20) entry2528 Trace2528To2560.prefixTo2548))

theorem frame2552 : frames 2552 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2552.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=24) entry2528 Trace2528To2560.prefixTo2552))

theorem frame2556 : frames 2556 = OppermannP2.CoupledLattice.Packed.Trace2528To2560.state2556.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2528) (n:=28) entry2528 Trace2528To2560.prefixTo2556))

theorem frame2560 : frames 2560 = OppermannP2.CoupledLattice.Packed.Trace2560To2580.state2560.frame :=
  congrArg State.frame (atStopped_eq entry2560)

theorem frame2564 : frames 2564 = OppermannP2.CoupledLattice.Packed.Trace2560To2580.state2564.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2560) (n:=4) entry2560 Trace2560To2580.prefixTo2564))

theorem frame2568 : frames 2568 = OppermannP2.CoupledLattice.Packed.Trace2560To2580.state2568.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2560) (n:=8) entry2560 Trace2560To2580.prefixTo2568))

theorem frame2572 : frames 2572 = OppermannP2.CoupledLattice.Packed.Trace2560To2580.state2572.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2560) (n:=12) entry2560 Trace2560To2580.prefixTo2572))

theorem frame2576 : frames 2576 = OppermannP2.CoupledLattice.Packed.Trace2560To2580.state2576.frame :=
  congrArg State.frame (atStopped_eq (stoppedRun_join
    (start:=0) (m:=2560) (n:=16) entry2560 Trace2560To2580.prefixTo2576))

theorem frame2580 : frames 2580 = OppermannP2.CoupledLattice.Packed.Trace2560To2580.state2580.frame :=
  congrArg State.frame (atStopped_eq through2580)

#print axioms verifiedTrace
#print axioms frame2580

end OppermannP2.CoupledLattice.Packed.StoppedTraceAssembled
