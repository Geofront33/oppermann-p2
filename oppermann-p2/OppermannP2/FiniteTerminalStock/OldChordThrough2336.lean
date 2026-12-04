import OppermannP2.FiniteTerminalStock.PhysicalAnchor1920
import OppermannP2.HalfTerminalQuadraticLatePackedArchive
import OppermannP2.HalfTerminalQuadraticStock64ChordObservation

/-! Validate shared affine windows using the archived physical states. -/

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.OldChordThrough2336

open OrdinaryPackedRuns
open ExtendedCover.Stock64 (observeHead)

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private theorem initial : observeHead 1920 physicalWords1920.headWords=true :=
  lateStockEq% "Archived affine endpoint 1920"

private theorem final1922 : observeHead 1922 Rebate800OrdinaryScanReads1920To1922.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1922"

private def recipe1921 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1920To1922.Stage1921.overrides,Rebate800OrdinaryScanReads1920To1922.Stage1921.pieces⟩,Rebate800OrdinaryScanReads1920To1922.Stage1921.quadraticRuns⟩,Rebate800OrdinaryScanReads1920To1922.Stage1921.fullRuns⟩

private def recipe1922 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1920To1922.Stage1922.overrides,Rebate800OrdinaryScanReads1920To1922.Stage1922.pieces⟩,Rebate800OrdinaryScanReads1920To1922.Stage1922.quadraticRuns⟩,Rebate800OrdinaryScanReads1920To1922.Stage1922.fullRuns⟩

private theorem middle1921 :
    (archivedHeadStep 1920 physicalWords1920 recipe1921).any (observeHead 1921)=true :=
  lateStockEq% "Archived affine projection 1921"

private theorem block1920 : OldProjectedBlock 1920 1922 physicalWords1920 Rebate800OrdinaryScanReads1920To1922.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1920To1922.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1920To1922.reads 1920 physicalWords1920
      [recipe1921,recipe1922]=some Rebate800OrdinaryScanReads1920To1922.packed from Rebate800OrdinaryScanReads1920To1922.checked)
    middle1921 final1922
private theorem final1924 : observeHead 1924 Rebate800OrdinaryScanReads1922To1924.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1924"

private def recipe1923 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1922To1924.Stage1923.overrides,Rebate800OrdinaryScanReads1922To1924.Stage1923.pieces⟩,Rebate800OrdinaryScanReads1922To1924.Stage1923.quadraticRuns⟩,Rebate800OrdinaryScanReads1922To1924.Stage1923.fullRuns⟩

private def recipe1924 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1922To1924.Stage1924.overrides,Rebate800OrdinaryScanReads1922To1924.Stage1924.pieces⟩,Rebate800OrdinaryScanReads1922To1924.Stage1924.quadraticRuns⟩,Rebate800OrdinaryScanReads1922To1924.Stage1924.fullRuns⟩

private theorem middle1923 :
    (archivedHeadStep 1922 Rebate800OrdinaryScanReads1920To1922.packed recipe1923).any (observeHead 1923)=true :=
  lateStockEq% "Archived affine projection 1923"

private theorem block1922 : OldProjectedBlock 1922 1924 Rebate800OrdinaryScanReads1920To1922.packed Rebate800OrdinaryScanReads1922To1924.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1922To1924.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1922To1924.reads 1922 Rebate800OrdinaryScanReads1920To1922.packed
      [recipe1923,recipe1924]=some Rebate800OrdinaryScanReads1922To1924.packed from Rebate800OrdinaryScanReads1922To1924.checked)
    middle1923 final1924
private theorem final1926 : observeHead 1926 Rebate800OrdinaryScanReads1924To1926.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1926"

private def recipe1925 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1924To1926.Stage1925.overrides,Rebate800OrdinaryScanReads1924To1926.Stage1925.pieces⟩,Rebate800OrdinaryScanReads1924To1926.Stage1925.quadraticRuns⟩,Rebate800OrdinaryScanReads1924To1926.Stage1925.fullRuns⟩

private def recipe1926 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1924To1926.Stage1926.overrides,Rebate800OrdinaryScanReads1924To1926.Stage1926.pieces⟩,Rebate800OrdinaryScanReads1924To1926.Stage1926.quadraticRuns⟩,Rebate800OrdinaryScanReads1924To1926.Stage1926.fullRuns⟩

private theorem middle1925 :
    (archivedHeadStep 1924 Rebate800OrdinaryScanReads1922To1924.packed recipe1925).any (observeHead 1925)=true :=
  lateStockEq% "Archived affine projection 1925"

private theorem block1924 : OldProjectedBlock 1924 1926 Rebate800OrdinaryScanReads1922To1924.packed Rebate800OrdinaryScanReads1924To1926.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1924To1926.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1924To1926.reads 1924 Rebate800OrdinaryScanReads1922To1924.packed
      [recipe1925,recipe1926]=some Rebate800OrdinaryScanReads1924To1926.packed from Rebate800OrdinaryScanReads1924To1926.checked)
    middle1925 final1926
private theorem final1928 : observeHead 1928 Rebate800OrdinaryScanReads1926To1928.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1928"

private def recipe1927 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1926To1928.Stage1927.overrides,Rebate800OrdinaryScanReads1926To1928.Stage1927.pieces⟩,Rebate800OrdinaryScanReads1926To1928.Stage1927.quadraticRuns⟩,Rebate800OrdinaryScanReads1926To1928.Stage1927.fullRuns⟩

private def recipe1928 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1926To1928.Stage1928.overrides,Rebate800OrdinaryScanReads1926To1928.Stage1928.pieces⟩,Rebate800OrdinaryScanReads1926To1928.Stage1928.quadraticRuns⟩,Rebate800OrdinaryScanReads1926To1928.Stage1928.fullRuns⟩

private theorem middle1927 :
    (archivedHeadStep 1926 Rebate800OrdinaryScanReads1924To1926.packed recipe1927).any (observeHead 1927)=true :=
  lateStockEq% "Archived affine projection 1927"

private theorem block1926 : OldProjectedBlock 1926 1928 Rebate800OrdinaryScanReads1924To1926.packed Rebate800OrdinaryScanReads1926To1928.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1926To1928.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1926To1928.reads 1926 Rebate800OrdinaryScanReads1924To1926.packed
      [recipe1927,recipe1928]=some Rebate800OrdinaryScanReads1926To1928.packed from Rebate800OrdinaryScanReads1926To1928.checked)
    middle1927 final1928
private theorem final1930 : observeHead 1930 Rebate800OrdinaryScanReads1928To1930.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1930"

private def recipe1929 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1928To1930.Stage1929.overrides,Rebate800OrdinaryScanReads1928To1930.Stage1929.pieces⟩,Rebate800OrdinaryScanReads1928To1930.Stage1929.quadraticRuns⟩,Rebate800OrdinaryScanReads1928To1930.Stage1929.fullRuns⟩

private def recipe1930 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1928To1930.Stage1930.overrides,Rebate800OrdinaryScanReads1928To1930.Stage1930.pieces⟩,Rebate800OrdinaryScanReads1928To1930.Stage1930.quadraticRuns⟩,Rebate800OrdinaryScanReads1928To1930.Stage1930.fullRuns⟩

private theorem middle1929 :
    (archivedHeadStep 1928 Rebate800OrdinaryScanReads1926To1928.packed recipe1929).any (observeHead 1929)=true :=
  lateStockEq% "Archived affine projection 1929"

private theorem block1928 : OldProjectedBlock 1928 1930 Rebate800OrdinaryScanReads1926To1928.packed Rebate800OrdinaryScanReads1928To1930.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1928To1930.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1928To1930.reads 1928 Rebate800OrdinaryScanReads1926To1928.packed
      [recipe1929,recipe1930]=some Rebate800OrdinaryScanReads1928To1930.packed from Rebate800OrdinaryScanReads1928To1930.checked)
    middle1929 final1930
private theorem final1932 : observeHead 1932 Rebate800OrdinaryScanReads1930To1932.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1932"

private def recipe1931 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1930To1932.Stage1931.overrides,Rebate800OrdinaryScanReads1930To1932.Stage1931.pieces⟩,Rebate800OrdinaryScanReads1930To1932.Stage1931.quadraticRuns⟩,Rebate800OrdinaryScanReads1930To1932.Stage1931.fullRuns⟩

private def recipe1932 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1930To1932.Stage1932.overrides,Rebate800OrdinaryScanReads1930To1932.Stage1932.pieces⟩,Rebate800OrdinaryScanReads1930To1932.Stage1932.quadraticRuns⟩,Rebate800OrdinaryScanReads1930To1932.Stage1932.fullRuns⟩

private theorem middle1931 :
    (archivedHeadStep 1930 Rebate800OrdinaryScanReads1928To1930.packed recipe1931).any (observeHead 1931)=true :=
  lateStockEq% "Archived affine projection 1931"

private theorem block1930 : OldProjectedBlock 1930 1932 Rebate800OrdinaryScanReads1928To1930.packed Rebate800OrdinaryScanReads1930To1932.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1930To1932.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1930To1932.reads 1930 Rebate800OrdinaryScanReads1928To1930.packed
      [recipe1931,recipe1932]=some Rebate800OrdinaryScanReads1930To1932.packed from Rebate800OrdinaryScanReads1930To1932.checked)
    middle1931 final1932
private theorem final1934 : observeHead 1934 Rebate800OrdinaryScanReads1932To1934.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1934"

private def recipe1933 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1932To1934.Stage1933.overrides,Rebate800OrdinaryScanReads1932To1934.Stage1933.pieces⟩,Rebate800OrdinaryScanReads1932To1934.Stage1933.quadraticRuns⟩,Rebate800OrdinaryScanReads1932To1934.Stage1933.fullRuns⟩

private def recipe1934 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1932To1934.Stage1934.overrides,Rebate800OrdinaryScanReads1932To1934.Stage1934.pieces⟩,Rebate800OrdinaryScanReads1932To1934.Stage1934.quadraticRuns⟩,Rebate800OrdinaryScanReads1932To1934.Stage1934.fullRuns⟩

private theorem middle1933 :
    (archivedHeadStep 1932 Rebate800OrdinaryScanReads1930To1932.packed recipe1933).any (observeHead 1933)=true :=
  lateStockEq% "Archived affine projection 1933"

private theorem block1932 : OldProjectedBlock 1932 1934 Rebate800OrdinaryScanReads1930To1932.packed Rebate800OrdinaryScanReads1932To1934.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1932To1934.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1932To1934.reads 1932 Rebate800OrdinaryScanReads1930To1932.packed
      [recipe1933,recipe1934]=some Rebate800OrdinaryScanReads1932To1934.packed from Rebate800OrdinaryScanReads1932To1934.checked)
    middle1933 final1934
private theorem final1936 : observeHead 1936 Rebate800OrdinaryScanReads1934To1936.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1936"

private def recipe1935 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1934To1936.Stage1935.overrides,Rebate800OrdinaryScanReads1934To1936.Stage1935.pieces⟩,Rebate800OrdinaryScanReads1934To1936.Stage1935.quadraticRuns⟩,Rebate800OrdinaryScanReads1934To1936.Stage1935.fullRuns⟩

private def recipe1936 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1934To1936.Stage1936.overrides,Rebate800OrdinaryScanReads1934To1936.Stage1936.pieces⟩,Rebate800OrdinaryScanReads1934To1936.Stage1936.quadraticRuns⟩,Rebate800OrdinaryScanReads1934To1936.Stage1936.fullRuns⟩

private theorem middle1935 :
    (archivedHeadStep 1934 Rebate800OrdinaryScanReads1932To1934.packed recipe1935).any (observeHead 1935)=true :=
  lateStockEq% "Archived affine projection 1935"

private theorem block1934 : OldProjectedBlock 1934 1936 Rebate800OrdinaryScanReads1932To1934.packed Rebate800OrdinaryScanReads1934To1936.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1934To1936.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1934To1936.reads 1934 Rebate800OrdinaryScanReads1932To1934.packed
      [recipe1935,recipe1936]=some Rebate800OrdinaryScanReads1934To1936.packed from Rebate800OrdinaryScanReads1934To1936.checked)
    middle1935 final1936
private theorem final1938 : observeHead 1938 Rebate800OrdinaryScanReads1936To1938.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1938"

private def recipe1937 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1936To1938.Stage1937.overrides,Rebate800OrdinaryScanReads1936To1938.Stage1937.pieces⟩,Rebate800OrdinaryScanReads1936To1938.Stage1937.quadraticRuns⟩,Rebate800OrdinaryScanReads1936To1938.Stage1937.fullRuns⟩

private def recipe1938 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1936To1938.Stage1938.overrides,Rebate800OrdinaryScanReads1936To1938.Stage1938.pieces⟩,Rebate800OrdinaryScanReads1936To1938.Stage1938.quadraticRuns⟩,Rebate800OrdinaryScanReads1936To1938.Stage1938.fullRuns⟩

private theorem middle1937 :
    (archivedHeadStep 1936 Rebate800OrdinaryScanReads1934To1936.packed recipe1937).any (observeHead 1937)=true :=
  lateStockEq% "Archived affine projection 1937"

private theorem block1936 : OldProjectedBlock 1936 1938 Rebate800OrdinaryScanReads1934To1936.packed Rebate800OrdinaryScanReads1936To1938.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1936To1938.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1936To1938.reads 1936 Rebate800OrdinaryScanReads1934To1936.packed
      [recipe1937,recipe1938]=some Rebate800OrdinaryScanReads1936To1938.packed from Rebate800OrdinaryScanReads1936To1938.checked)
    middle1937 final1938
private theorem final1940 : observeHead 1940 Rebate800OrdinaryScanReads1938To1940.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1940"

private def recipe1939 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1938To1940.Stage1939.overrides,Rebate800OrdinaryScanReads1938To1940.Stage1939.pieces⟩,Rebate800OrdinaryScanReads1938To1940.Stage1939.quadraticRuns⟩,Rebate800OrdinaryScanReads1938To1940.Stage1939.fullRuns⟩

private def recipe1940 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1938To1940.Stage1940.overrides,Rebate800OrdinaryScanReads1938To1940.Stage1940.pieces⟩,Rebate800OrdinaryScanReads1938To1940.Stage1940.quadraticRuns⟩,Rebate800OrdinaryScanReads1938To1940.Stage1940.fullRuns⟩

private theorem middle1939 :
    (archivedHeadStep 1938 Rebate800OrdinaryScanReads1936To1938.packed recipe1939).any (observeHead 1939)=true :=
  lateStockEq% "Archived affine projection 1939"

private theorem block1938 : OldProjectedBlock 1938 1940 Rebate800OrdinaryScanReads1936To1938.packed Rebate800OrdinaryScanReads1938To1940.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1938To1940.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1938To1940.reads 1938 Rebate800OrdinaryScanReads1936To1938.packed
      [recipe1939,recipe1940]=some Rebate800OrdinaryScanReads1938To1940.packed from Rebate800OrdinaryScanReads1938To1940.checked)
    middle1939 final1940
private theorem final1942 : observeHead 1942 Rebate800OrdinaryScanReads1940To1942.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1942"

private def recipe1941 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1940To1942.Stage1941.overrides,Rebate800OrdinaryScanReads1940To1942.Stage1941.pieces⟩,Rebate800OrdinaryScanReads1940To1942.Stage1941.quadraticRuns⟩,Rebate800OrdinaryScanReads1940To1942.Stage1941.fullRuns⟩

private def recipe1942 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1940To1942.Stage1942.overrides,Rebate800OrdinaryScanReads1940To1942.Stage1942.pieces⟩,Rebate800OrdinaryScanReads1940To1942.Stage1942.quadraticRuns⟩,Rebate800OrdinaryScanReads1940To1942.Stage1942.fullRuns⟩

private theorem middle1941 :
    (archivedHeadStep 1940 Rebate800OrdinaryScanReads1938To1940.packed recipe1941).any (observeHead 1941)=true :=
  lateStockEq% "Archived affine projection 1941"

private theorem block1940 : OldProjectedBlock 1940 1942 Rebate800OrdinaryScanReads1938To1940.packed Rebate800OrdinaryScanReads1940To1942.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1940To1942.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1940To1942.reads 1940 Rebate800OrdinaryScanReads1938To1940.packed
      [recipe1941,recipe1942]=some Rebate800OrdinaryScanReads1940To1942.packed from Rebate800OrdinaryScanReads1940To1942.checked)
    middle1941 final1942
private theorem final1944 : observeHead 1944 Rebate800OrdinaryScanReads1942To1944.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1944"

private def recipe1943 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1942To1944.Stage1943.overrides,Rebate800OrdinaryScanReads1942To1944.Stage1943.pieces⟩,Rebate800OrdinaryScanReads1942To1944.Stage1943.quadraticRuns⟩,Rebate800OrdinaryScanReads1942To1944.Stage1943.fullRuns⟩

private def recipe1944 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1942To1944.Stage1944.overrides,Rebate800OrdinaryScanReads1942To1944.Stage1944.pieces⟩,Rebate800OrdinaryScanReads1942To1944.Stage1944.quadraticRuns⟩,Rebate800OrdinaryScanReads1942To1944.Stage1944.fullRuns⟩

private theorem middle1943 :
    (archivedHeadStep 1942 Rebate800OrdinaryScanReads1940To1942.packed recipe1943).any (observeHead 1943)=true :=
  lateStockEq% "Archived affine projection 1943"

private theorem block1942 : OldProjectedBlock 1942 1944 Rebate800OrdinaryScanReads1940To1942.packed Rebate800OrdinaryScanReads1942To1944.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1942To1944.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1942To1944.reads 1942 Rebate800OrdinaryScanReads1940To1942.packed
      [recipe1943,recipe1944]=some Rebate800OrdinaryScanReads1942To1944.packed from Rebate800OrdinaryScanReads1942To1944.checked)
    middle1943 final1944
private theorem final1946 : observeHead 1946 Rebate800OrdinaryScanReads1944To1946.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1946"

private def recipe1945 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1944To1946.Stage1945.overrides,Rebate800OrdinaryScanReads1944To1946.Stage1945.pieces⟩,Rebate800OrdinaryScanReads1944To1946.Stage1945.quadraticRuns⟩,Rebate800OrdinaryScanReads1944To1946.Stage1945.fullRuns⟩

private def recipe1946 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1944To1946.Stage1946.overrides,Rebate800OrdinaryScanReads1944To1946.Stage1946.pieces⟩,Rebate800OrdinaryScanReads1944To1946.Stage1946.quadraticRuns⟩,Rebate800OrdinaryScanReads1944To1946.Stage1946.fullRuns⟩

private theorem middle1945 :
    (archivedHeadStep 1944 Rebate800OrdinaryScanReads1942To1944.packed recipe1945).any (observeHead 1945)=true :=
  lateStockEq% "Archived affine projection 1945"

private theorem block1944 : OldProjectedBlock 1944 1946 Rebate800OrdinaryScanReads1942To1944.packed Rebate800OrdinaryScanReads1944To1946.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1944To1946.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1944To1946.reads 1944 Rebate800OrdinaryScanReads1942To1944.packed
      [recipe1945,recipe1946]=some Rebate800OrdinaryScanReads1944To1946.packed from Rebate800OrdinaryScanReads1944To1946.checked)
    middle1945 final1946
private theorem final1948 : observeHead 1948 Rebate800OrdinaryScanReads1946To1948.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1948"

private def recipe1947 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1946To1948.Stage1947.overrides,Rebate800OrdinaryScanReads1946To1948.Stage1947.pieces⟩,Rebate800OrdinaryScanReads1946To1948.Stage1947.quadraticRuns⟩,Rebate800OrdinaryScanReads1946To1948.Stage1947.fullRuns⟩

private def recipe1948 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1946To1948.Stage1948.overrides,Rebate800OrdinaryScanReads1946To1948.Stage1948.pieces⟩,Rebate800OrdinaryScanReads1946To1948.Stage1948.quadraticRuns⟩,Rebate800OrdinaryScanReads1946To1948.Stage1948.fullRuns⟩

private theorem middle1947 :
    (archivedHeadStep 1946 Rebate800OrdinaryScanReads1944To1946.packed recipe1947).any (observeHead 1947)=true :=
  lateStockEq% "Archived affine projection 1947"

private theorem block1946 : OldProjectedBlock 1946 1948 Rebate800OrdinaryScanReads1944To1946.packed Rebate800OrdinaryScanReads1946To1948.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1946To1948.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1946To1948.reads 1946 Rebate800OrdinaryScanReads1944To1946.packed
      [recipe1947,recipe1948]=some Rebate800OrdinaryScanReads1946To1948.packed from Rebate800OrdinaryScanReads1946To1948.checked)
    middle1947 final1948
private theorem final1950 : observeHead 1950 Rebate800OrdinaryScanReads1948To1950.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1950"

private def recipe1949 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1948To1950.Stage1949.overrides,Rebate800OrdinaryScanReads1948To1950.Stage1949.pieces⟩,Rebate800OrdinaryScanReads1948To1950.Stage1949.quadraticRuns⟩,Rebate800OrdinaryScanReads1948To1950.Stage1949.fullRuns⟩

private def recipe1950 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1948To1950.Stage1950.overrides,Rebate800OrdinaryScanReads1948To1950.Stage1950.pieces⟩,Rebate800OrdinaryScanReads1948To1950.Stage1950.quadraticRuns⟩,Rebate800OrdinaryScanReads1948To1950.Stage1950.fullRuns⟩

private theorem middle1949 :
    (archivedHeadStep 1948 Rebate800OrdinaryScanReads1946To1948.packed recipe1949).any (observeHead 1949)=true :=
  lateStockEq% "Archived affine projection 1949"

private theorem block1948 : OldProjectedBlock 1948 1950 Rebate800OrdinaryScanReads1946To1948.packed Rebate800OrdinaryScanReads1948To1950.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1948To1950.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1948To1950.reads 1948 Rebate800OrdinaryScanReads1946To1948.packed
      [recipe1949,recipe1950]=some Rebate800OrdinaryScanReads1948To1950.packed from Rebate800OrdinaryScanReads1948To1950.checked)
    middle1949 final1950
private theorem final1952 : observeHead 1952 Rebate800OrdinaryScanReads1950To1952.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1952"

private def recipe1951 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1950To1952.Stage1951.overrides,Rebate800OrdinaryScanReads1950To1952.Stage1951.pieces⟩,Rebate800OrdinaryScanReads1950To1952.Stage1951.quadraticRuns⟩,Rebate800OrdinaryScanReads1950To1952.Stage1951.fullRuns⟩

private def recipe1952 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1950To1952.Stage1952.overrides,Rebate800OrdinaryScanReads1950To1952.Stage1952.pieces⟩,Rebate800OrdinaryScanReads1950To1952.Stage1952.quadraticRuns⟩,Rebate800OrdinaryScanReads1950To1952.Stage1952.fullRuns⟩

private theorem middle1951 :
    (archivedHeadStep 1950 Rebate800OrdinaryScanReads1948To1950.packed recipe1951).any (observeHead 1951)=true :=
  lateStockEq% "Archived affine projection 1951"

private theorem block1950 : OldProjectedBlock 1950 1952 Rebate800OrdinaryScanReads1948To1950.packed Rebate800OrdinaryScanReads1950To1952.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1950To1952.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1950To1952.reads 1950 Rebate800OrdinaryScanReads1948To1950.packed
      [recipe1951,recipe1952]=some Rebate800OrdinaryScanReads1950To1952.packed from Rebate800OrdinaryScanReads1950To1952.checked)
    middle1951 final1952
private theorem final1954 : observeHead 1954 Rebate800OrdinaryScanReads1952To1954.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1954"

private def recipe1953 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1952To1954.Stage1953.overrides,Rebate800OrdinaryScanReads1952To1954.Stage1953.pieces⟩,Rebate800OrdinaryScanReads1952To1954.Stage1953.quadraticRuns⟩,Rebate800OrdinaryScanReads1952To1954.Stage1953.fullRuns⟩

private def recipe1954 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1952To1954.Stage1954.overrides,Rebate800OrdinaryScanReads1952To1954.Stage1954.pieces⟩,Rebate800OrdinaryScanReads1952To1954.Stage1954.quadraticRuns⟩,Rebate800OrdinaryScanReads1952To1954.Stage1954.fullRuns⟩

private theorem middle1953 :
    (archivedHeadStep 1952 Rebate800OrdinaryScanReads1950To1952.packed recipe1953).any (observeHead 1953)=true :=
  lateStockEq% "Archived affine projection 1953"

private theorem block1952 : OldProjectedBlock 1952 1954 Rebate800OrdinaryScanReads1950To1952.packed Rebate800OrdinaryScanReads1952To1954.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1952To1954.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1952To1954.reads 1952 Rebate800OrdinaryScanReads1950To1952.packed
      [recipe1953,recipe1954]=some Rebate800OrdinaryScanReads1952To1954.packed from Rebate800OrdinaryScanReads1952To1954.checked)
    middle1953 final1954
private theorem final1956 : observeHead 1956 Rebate800OrdinaryScanReads1954To1956.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1956"

private def recipe1955 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1954To1956.Stage1955.overrides,Rebate800OrdinaryScanReads1954To1956.Stage1955.pieces⟩,Rebate800OrdinaryScanReads1954To1956.Stage1955.quadraticRuns⟩,Rebate800OrdinaryScanReads1954To1956.Stage1955.fullRuns⟩

private def recipe1956 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1954To1956.Stage1956.overrides,Rebate800OrdinaryScanReads1954To1956.Stage1956.pieces⟩,Rebate800OrdinaryScanReads1954To1956.Stage1956.quadraticRuns⟩,Rebate800OrdinaryScanReads1954To1956.Stage1956.fullRuns⟩

private theorem middle1955 :
    (archivedHeadStep 1954 Rebate800OrdinaryScanReads1952To1954.packed recipe1955).any (observeHead 1955)=true :=
  lateStockEq% "Archived affine projection 1955"

private theorem block1954 : OldProjectedBlock 1954 1956 Rebate800OrdinaryScanReads1952To1954.packed Rebate800OrdinaryScanReads1954To1956.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1954To1956.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1954To1956.reads 1954 Rebate800OrdinaryScanReads1952To1954.packed
      [recipe1955,recipe1956]=some Rebate800OrdinaryScanReads1954To1956.packed from Rebate800OrdinaryScanReads1954To1956.checked)
    middle1955 final1956
private theorem final1958 : observeHead 1958 Rebate800OrdinaryScanReads1956To1958.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1958"

private def recipe1957 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1956To1958.Stage1957.overrides,Rebate800OrdinaryScanReads1956To1958.Stage1957.pieces⟩,Rebate800OrdinaryScanReads1956To1958.Stage1957.quadraticRuns⟩,Rebate800OrdinaryScanReads1956To1958.Stage1957.fullRuns⟩

private def recipe1958 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1956To1958.Stage1958.overrides,Rebate800OrdinaryScanReads1956To1958.Stage1958.pieces⟩,Rebate800OrdinaryScanReads1956To1958.Stage1958.quadraticRuns⟩,Rebate800OrdinaryScanReads1956To1958.Stage1958.fullRuns⟩

private theorem middle1957 :
    (archivedHeadStep 1956 Rebate800OrdinaryScanReads1954To1956.packed recipe1957).any (observeHead 1957)=true :=
  lateStockEq% "Archived affine projection 1957"

private theorem block1956 : OldProjectedBlock 1956 1958 Rebate800OrdinaryScanReads1954To1956.packed Rebate800OrdinaryScanReads1956To1958.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1956To1958.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1956To1958.reads 1956 Rebate800OrdinaryScanReads1954To1956.packed
      [recipe1957,recipe1958]=some Rebate800OrdinaryScanReads1956To1958.packed from Rebate800OrdinaryScanReads1956To1958.checked)
    middle1957 final1958
private theorem final1960 : observeHead 1960 Rebate800OrdinaryScanReads1958To1960.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1960"

private def recipe1959 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1958To1960.Stage1959.overrides,Rebate800OrdinaryScanReads1958To1960.Stage1959.pieces⟩,Rebate800OrdinaryScanReads1958To1960.Stage1959.quadraticRuns⟩,Rebate800OrdinaryScanReads1958To1960.Stage1959.fullRuns⟩

private def recipe1960 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1958To1960.Stage1960.overrides,Rebate800OrdinaryScanReads1958To1960.Stage1960.pieces⟩,Rebate800OrdinaryScanReads1958To1960.Stage1960.quadraticRuns⟩,Rebate800OrdinaryScanReads1958To1960.Stage1960.fullRuns⟩

private theorem middle1959 :
    (archivedHeadStep 1958 Rebate800OrdinaryScanReads1956To1958.packed recipe1959).any (observeHead 1959)=true :=
  lateStockEq% "Archived affine projection 1959"

private theorem block1958 : OldProjectedBlock 1958 1960 Rebate800OrdinaryScanReads1956To1958.packed Rebate800OrdinaryScanReads1958To1960.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1958To1960.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1958To1960.reads 1958 Rebate800OrdinaryScanReads1956To1958.packed
      [recipe1959,recipe1960]=some Rebate800OrdinaryScanReads1958To1960.packed from Rebate800OrdinaryScanReads1958To1960.checked)
    middle1959 final1960
private theorem final1962 : observeHead 1962 Rebate800OrdinaryScanReads1960To1962.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1962"

private def recipe1961 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1960To1962.Stage1961.overrides,Rebate800OrdinaryScanReads1960To1962.Stage1961.pieces⟩,Rebate800OrdinaryScanReads1960To1962.Stage1961.quadraticRuns⟩,Rebate800OrdinaryScanReads1960To1962.Stage1961.fullRuns⟩

private def recipe1962 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1960To1962.Stage1962.overrides,Rebate800OrdinaryScanReads1960To1962.Stage1962.pieces⟩,Rebate800OrdinaryScanReads1960To1962.Stage1962.quadraticRuns⟩,Rebate800OrdinaryScanReads1960To1962.Stage1962.fullRuns⟩

private theorem middle1961 :
    (archivedHeadStep 1960 Rebate800OrdinaryScanReads1958To1960.packed recipe1961).any (observeHead 1961)=true :=
  lateStockEq% "Archived affine projection 1961"

private theorem block1960 : OldProjectedBlock 1960 1962 Rebate800OrdinaryScanReads1958To1960.packed Rebate800OrdinaryScanReads1960To1962.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1960To1962.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1960To1962.reads 1960 Rebate800OrdinaryScanReads1958To1960.packed
      [recipe1961,recipe1962]=some Rebate800OrdinaryScanReads1960To1962.packed from Rebate800OrdinaryScanReads1960To1962.checked)
    middle1961 final1962
private theorem final1963 : observeHead 1963 Rebate800OrdinaryScanReads1962To1963.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1963"

private theorem block1962 : OldProjectedBlock 1962 1963 Rebate800OrdinaryScanReads1960To1962.packed Rebate800OrdinaryScanReads1962To1963.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1962To1963.block (by decide) final1963
private theorem final1964 : observeHead 1964 Rebate800OrdinaryScanReads1963To1964.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1964"

private theorem block1963 : OldProjectedBlock 1963 1964 Rebate800OrdinaryScanReads1962To1963.packed Rebate800OrdinaryScanReads1963To1964.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1963To1964.block (by decide) final1964
private theorem final1965 : observeHead 1965 Rebate800OrdinaryScanReads1964To1965.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1965"

private theorem block1964 : OldProjectedBlock 1964 1965 Rebate800OrdinaryScanReads1963To1964.packed Rebate800OrdinaryScanReads1964To1965.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1964To1965.block (by decide) final1965
private theorem final1966 : observeHead 1966 Rebate800OrdinaryScanReads1965To1966.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1966"

private theorem block1965 : OldProjectedBlock 1965 1966 Rebate800OrdinaryScanReads1964To1965.packed Rebate800OrdinaryScanReads1965To1966.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1965To1966.block (by decide) final1966
private theorem final1968 : observeHead 1968 Rebate800OrdinaryScanReads1966To1968.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1968"

private def recipe1967 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1966To1968.Stage1967.overrides,Rebate800OrdinaryScanReads1966To1968.Stage1967.pieces⟩,Rebate800OrdinaryScanReads1966To1968.Stage1967.quadraticRuns⟩,Rebate800OrdinaryScanReads1966To1968.Stage1967.fullRuns⟩

private def recipe1968 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1966To1968.Stage1968.overrides,Rebate800OrdinaryScanReads1966To1968.Stage1968.pieces⟩,Rebate800OrdinaryScanReads1966To1968.Stage1968.quadraticRuns⟩,Rebate800OrdinaryScanReads1966To1968.Stage1968.fullRuns⟩

private theorem middle1967 :
    (archivedHeadStep 1966 Rebate800OrdinaryScanReads1965To1966.packed recipe1967).any (observeHead 1967)=true :=
  lateStockEq% "Archived affine projection 1967"

private theorem block1966 : OldProjectedBlock 1966 1968 Rebate800OrdinaryScanReads1965To1966.packed Rebate800OrdinaryScanReads1966To1968.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1966To1968.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1966To1968.reads 1966 Rebate800OrdinaryScanReads1965To1966.packed
      [recipe1967,recipe1968]=some Rebate800OrdinaryScanReads1966To1968.packed from Rebate800OrdinaryScanReads1966To1968.checked)
    middle1967 final1968
private theorem final1969 : observeHead 1969 Rebate800OrdinaryScanReads1968To1969.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1969"

private theorem block1968 : OldProjectedBlock 1968 1969 Rebate800OrdinaryScanReads1966To1968.packed Rebate800OrdinaryScanReads1968To1969.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1968To1969.block (by decide) final1969
private theorem final1970 : observeHead 1970 Rebate800OrdinaryScanReads1969To1970.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1970"

private theorem block1969 : OldProjectedBlock 1969 1970 Rebate800OrdinaryScanReads1968To1969.packed Rebate800OrdinaryScanReads1969To1970.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1969To1970.block (by decide) final1970
private theorem final1972 : observeHead 1972 Rebate800OrdinaryScanReads1970To1972.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1972"

private def recipe1971 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1970To1972.Stage1971.overrides,Rebate800OrdinaryScanReads1970To1972.Stage1971.pieces⟩,Rebate800OrdinaryScanReads1970To1972.Stage1971.quadraticRuns⟩,Rebate800OrdinaryScanReads1970To1972.Stage1971.fullRuns⟩

private def recipe1972 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1970To1972.Stage1972.overrides,Rebate800OrdinaryScanReads1970To1972.Stage1972.pieces⟩,Rebate800OrdinaryScanReads1970To1972.Stage1972.quadraticRuns⟩,Rebate800OrdinaryScanReads1970To1972.Stage1972.fullRuns⟩

private theorem middle1971 :
    (archivedHeadStep 1970 Rebate800OrdinaryScanReads1969To1970.packed recipe1971).any (observeHead 1971)=true :=
  lateStockEq% "Archived affine projection 1971"

private theorem block1970 : OldProjectedBlock 1970 1972 Rebate800OrdinaryScanReads1969To1970.packed Rebate800OrdinaryScanReads1970To1972.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1970To1972.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1970To1972.reads 1970 Rebate800OrdinaryScanReads1969To1970.packed
      [recipe1971,recipe1972]=some Rebate800OrdinaryScanReads1970To1972.packed from Rebate800OrdinaryScanReads1970To1972.checked)
    middle1971 final1972
private theorem final1973 : observeHead 1973 Rebate800OrdinaryScanReads1972To1973.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1973"

private theorem block1972 : OldProjectedBlock 1972 1973 Rebate800OrdinaryScanReads1970To1972.packed Rebate800OrdinaryScanReads1972To1973.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1972To1973.block (by decide) final1973
private theorem final1974 : observeHead 1974 Rebate800OrdinaryScanReads1973To1974.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1974"

private theorem block1973 : OldProjectedBlock 1973 1974 Rebate800OrdinaryScanReads1972To1973.packed Rebate800OrdinaryScanReads1973To1974.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1973To1974.block (by decide) final1974
private theorem final1976 : observeHead 1976 Rebate800OrdinaryScanReads1974To1976.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1976"

private def recipe1975 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1974To1976.Stage1975.overrides,Rebate800OrdinaryScanReads1974To1976.Stage1975.pieces⟩,Rebate800OrdinaryScanReads1974To1976.Stage1975.quadraticRuns⟩,Rebate800OrdinaryScanReads1974To1976.Stage1975.fullRuns⟩

private def recipe1976 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1974To1976.Stage1976.overrides,Rebate800OrdinaryScanReads1974To1976.Stage1976.pieces⟩,Rebate800OrdinaryScanReads1974To1976.Stage1976.quadraticRuns⟩,Rebate800OrdinaryScanReads1974To1976.Stage1976.fullRuns⟩

private theorem middle1975 :
    (archivedHeadStep 1974 Rebate800OrdinaryScanReads1973To1974.packed recipe1975).any (observeHead 1975)=true :=
  lateStockEq% "Archived affine projection 1975"

private theorem block1974 : OldProjectedBlock 1974 1976 Rebate800OrdinaryScanReads1973To1974.packed Rebate800OrdinaryScanReads1974To1976.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1974To1976.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1974To1976.reads 1974 Rebate800OrdinaryScanReads1973To1974.packed
      [recipe1975,recipe1976]=some Rebate800OrdinaryScanReads1974To1976.packed from Rebate800OrdinaryScanReads1974To1976.checked)
    middle1975 final1976
private theorem final1978 : observeHead 1978 Rebate800OrdinaryScanReads1976To1978.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1978"

private def recipe1977 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1976To1978.Stage1977.overrides,Rebate800OrdinaryScanReads1976To1978.Stage1977.pieces⟩,Rebate800OrdinaryScanReads1976To1978.Stage1977.quadraticRuns⟩,Rebate800OrdinaryScanReads1976To1978.Stage1977.fullRuns⟩

private def recipe1978 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1976To1978.Stage1978.overrides,Rebate800OrdinaryScanReads1976To1978.Stage1978.pieces⟩,Rebate800OrdinaryScanReads1976To1978.Stage1978.quadraticRuns⟩,Rebate800OrdinaryScanReads1976To1978.Stage1978.fullRuns⟩

private theorem middle1977 :
    (archivedHeadStep 1976 Rebate800OrdinaryScanReads1974To1976.packed recipe1977).any (observeHead 1977)=true :=
  lateStockEq% "Archived affine projection 1977"

private theorem block1976 : OldProjectedBlock 1976 1978 Rebate800OrdinaryScanReads1974To1976.packed Rebate800OrdinaryScanReads1976To1978.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1976To1978.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1976To1978.reads 1976 Rebate800OrdinaryScanReads1974To1976.packed
      [recipe1977,recipe1978]=some Rebate800OrdinaryScanReads1976To1978.packed from Rebate800OrdinaryScanReads1976To1978.checked)
    middle1977 final1978
private theorem final1979 : observeHead 1979 Rebate800OrdinaryScanReads1978To1979.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1979"

private theorem block1978 : OldProjectedBlock 1978 1979 Rebate800OrdinaryScanReads1976To1978.packed Rebate800OrdinaryScanReads1978To1979.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1978To1979.block (by decide) final1979
private theorem final1980 : observeHead 1980 Rebate800OrdinaryScanReads1979To1980.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1980"

private theorem block1979 : OldProjectedBlock 1979 1980 Rebate800OrdinaryScanReads1978To1979.packed Rebate800OrdinaryScanReads1979To1980.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1979To1980.block (by decide) final1980
private theorem final1981 : observeHead 1981 Rebate800OrdinaryScanReads1980To1981.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1981"

private theorem block1980 : OldProjectedBlock 1980 1981 Rebate800OrdinaryScanReads1979To1980.packed Rebate800OrdinaryScanReads1980To1981.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1980To1981.block (by decide) final1981
private theorem final1982 : observeHead 1982 Rebate800OrdinaryScanReads1981To1982.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1982"

private theorem block1981 : OldProjectedBlock 1981 1982 Rebate800OrdinaryScanReads1980To1981.packed Rebate800OrdinaryScanReads1981To1982.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1981To1982.block (by decide) final1982
private theorem final1984 : observeHead 1984 Rebate800OrdinaryScanReads1982To1984.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1984"

private def recipe1983 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1982To1984.Stage1983.overrides,Rebate800OrdinaryScanReads1982To1984.Stage1983.pieces⟩,Rebate800OrdinaryScanReads1982To1984.Stage1983.quadraticRuns⟩,Rebate800OrdinaryScanReads1982To1984.Stage1983.fullRuns⟩

private def recipe1984 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1982To1984.Stage1984.overrides,Rebate800OrdinaryScanReads1982To1984.Stage1984.pieces⟩,Rebate800OrdinaryScanReads1982To1984.Stage1984.quadraticRuns⟩,Rebate800OrdinaryScanReads1982To1984.Stage1984.fullRuns⟩

private theorem middle1983 :
    (archivedHeadStep 1982 Rebate800OrdinaryScanReads1981To1982.packed recipe1983).any (observeHead 1983)=true :=
  lateStockEq% "Archived affine projection 1983"

private theorem block1982 : OldProjectedBlock 1982 1984 Rebate800OrdinaryScanReads1981To1982.packed Rebate800OrdinaryScanReads1982To1984.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1982To1984.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1982To1984.reads 1982 Rebate800OrdinaryScanReads1981To1982.packed
      [recipe1983,recipe1984]=some Rebate800OrdinaryScanReads1982To1984.packed from Rebate800OrdinaryScanReads1982To1984.checked)
    middle1983 final1984
private theorem final1985 : observeHead 1985 Rebate800OrdinaryScanReads1984To1985.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1985"

private theorem block1984 : OldProjectedBlock 1984 1985 Rebate800OrdinaryScanReads1982To1984.packed Rebate800OrdinaryScanReads1984To1985.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1984To1985.block (by decide) final1985
private theorem final1986 : observeHead 1986 Rebate800OrdinaryScanReads1985To1986.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1986"

private theorem block1985 : OldProjectedBlock 1985 1986 Rebate800OrdinaryScanReads1984To1985.packed Rebate800OrdinaryScanReads1985To1986.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1985To1986.block (by decide) final1986
private theorem final1987 : observeHead 1987 Rebate800OrdinaryScanReads1986To1987.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1987"

private theorem block1986 : OldProjectedBlock 1986 1987 Rebate800OrdinaryScanReads1985To1986.packed Rebate800OrdinaryScanReads1986To1987.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1986To1987.block (by decide) final1987
private theorem final1988 : observeHead 1988 Rebate800OrdinaryScanReads1987To1988.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1988"

private theorem block1987 : OldProjectedBlock 1987 1988 Rebate800OrdinaryScanReads1986To1987.packed Rebate800OrdinaryScanReads1987To1988.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1987To1988.block (by decide) final1988
private theorem final1990 : observeHead 1990 Rebate800OrdinaryScanReads1988To1990.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1990"

private def recipe1989 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1988To1990.Stage1989.overrides,Rebate800OrdinaryScanReads1988To1990.Stage1989.pieces⟩,Rebate800OrdinaryScanReads1988To1990.Stage1989.quadraticRuns⟩,Rebate800OrdinaryScanReads1988To1990.Stage1989.fullRuns⟩

private def recipe1990 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads1988To1990.Stage1990.overrides,Rebate800OrdinaryScanReads1988To1990.Stage1990.pieces⟩,Rebate800OrdinaryScanReads1988To1990.Stage1990.quadraticRuns⟩,Rebate800OrdinaryScanReads1988To1990.Stage1990.fullRuns⟩

private theorem middle1989 :
    (archivedHeadStep 1988 Rebate800OrdinaryScanReads1987To1988.packed recipe1989).any (observeHead 1989)=true :=
  lateStockEq% "Archived affine projection 1989"

private theorem block1988 : OldProjectedBlock 1988 1990 Rebate800OrdinaryScanReads1987To1988.packed Rebate800OrdinaryScanReads1988To1990.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads1988To1990.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads1988To1990.reads 1988 Rebate800OrdinaryScanReads1987To1988.packed
      [recipe1989,recipe1990]=some Rebate800OrdinaryScanReads1988To1990.packed from Rebate800OrdinaryScanReads1988To1990.checked)
    middle1989 final1990
private theorem final1991 : observeHead 1991 Rebate800OrdinaryScanReads1990To1991.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1991"

private theorem block1990 : OldProjectedBlock 1990 1991 Rebate800OrdinaryScanReads1988To1990.packed Rebate800OrdinaryScanReads1990To1991.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1990To1991.block (by decide) final1991
private theorem final1992 : observeHead 1992 Rebate800OrdinaryScanReads1991To1992.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1992"

private theorem block1991 : OldProjectedBlock 1991 1992 Rebate800OrdinaryScanReads1990To1991.packed Rebate800OrdinaryScanReads1991To1992.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1991To1992.block (by decide) final1992
private theorem final1993 : observeHead 1993 Rebate800OrdinaryScanReads1992To1993.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1993"

private theorem block1992 : OldProjectedBlock 1992 1993 Rebate800OrdinaryScanReads1991To1992.packed Rebate800OrdinaryScanReads1992To1993.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1992To1993.block (by decide) final1993
private theorem final1994 : observeHead 1994 Rebate800OrdinaryScanReads1993To1994.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1994"

private theorem block1993 : OldProjectedBlock 1993 1994 Rebate800OrdinaryScanReads1992To1993.packed Rebate800OrdinaryScanReads1993To1994.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1993To1994.block (by decide) final1994
private theorem final1995 : observeHead 1995 Rebate800OrdinaryScanReads1994To1995.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1995"

private theorem block1994 : OldProjectedBlock 1994 1995 Rebate800OrdinaryScanReads1993To1994.packed Rebate800OrdinaryScanReads1994To1995.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1994To1995.block (by decide) final1995
private theorem final1996 : observeHead 1996 Rebate800OrdinaryScanReads1995To1996.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1996"

private theorem block1995 : OldProjectedBlock 1995 1996 Rebate800OrdinaryScanReads1994To1995.packed Rebate800OrdinaryScanReads1995To1996.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1995To1996.block (by decide) final1996
private theorem final1997 : observeHead 1997 Rebate800OrdinaryScanReads1996To1997.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1997"

private theorem block1996 : OldProjectedBlock 1996 1997 Rebate800OrdinaryScanReads1995To1996.packed Rebate800OrdinaryScanReads1996To1997.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1996To1997.block (by decide) final1997
private theorem final1998 : observeHead 1998 Rebate800OrdinaryScanReads1997To1998.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1998"

private theorem block1997 : OldProjectedBlock 1997 1998 Rebate800OrdinaryScanReads1996To1997.packed Rebate800OrdinaryScanReads1997To1998.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1997To1998.block (by decide) final1998
private theorem final1999 : observeHead 1999 Rebate800OrdinaryScanReads1998To1999.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 1999"

private theorem block1998 : OldProjectedBlock 1998 1999 Rebate800OrdinaryScanReads1997To1998.packed Rebate800OrdinaryScanReads1998To1999.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1998To1999.block (by decide) final1999
private theorem final2000 : observeHead 2000 Rebate800OrdinaryScanReads1999To2000.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2000"

private theorem block1999 : OldProjectedBlock 1999 2000 Rebate800OrdinaryScanReads1998To1999.packed Rebate800OrdinaryScanReads1999To2000.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads1999To2000.block (by decide) final2000
private theorem final2001 : observeHead 2001 Rebate800OrdinaryScanReads2000To2001.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2001"

private theorem block2000 : OldProjectedBlock 2000 2001 Rebate800OrdinaryScanReads1999To2000.packed Rebate800OrdinaryScanReads2000To2001.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2000To2001.block (by decide) final2001
private theorem final2002 : observeHead 2002 Rebate800OrdinaryScanReads2001To2002.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2002"

private theorem block2001 : OldProjectedBlock 2001 2002 Rebate800OrdinaryScanReads2000To2001.packed Rebate800OrdinaryScanReads2001To2002.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2001To2002.block (by decide) final2002
private theorem final2003 : observeHead 2003 Rebate800OrdinaryScanReads2002To2003.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2003"

private theorem block2002 : OldProjectedBlock 2002 2003 Rebate800OrdinaryScanReads2001To2002.packed Rebate800OrdinaryScanReads2002To2003.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2002To2003.block (by decide) final2003
private theorem final2004 : observeHead 2004 Rebate800OrdinaryScanReads2003To2004.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2004"

private theorem block2003 : OldProjectedBlock 2003 2004 Rebate800OrdinaryScanReads2002To2003.packed Rebate800OrdinaryScanReads2003To2004.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2003To2004.block (by decide) final2004
private theorem final2005 : observeHead 2005 Rebate800OrdinaryScanReads2004To2005.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2005"

private theorem block2004 : OldProjectedBlock 2004 2005 Rebate800OrdinaryScanReads2003To2004.packed Rebate800OrdinaryScanReads2004To2005.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2004To2005.block (by decide) final2005
private theorem final2006 : observeHead 2006 Rebate800OrdinaryScanReads2005To2006.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2006"

private theorem block2005 : OldProjectedBlock 2005 2006 Rebate800OrdinaryScanReads2004To2005.packed Rebate800OrdinaryScanReads2005To2006.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2005To2006.block (by decide) final2006
private theorem final2007 : observeHead 2007 Rebate800OrdinaryScanReads2006To2007.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2007"

private theorem block2006 : OldProjectedBlock 2006 2007 Rebate800OrdinaryScanReads2005To2006.packed Rebate800OrdinaryScanReads2006To2007.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2006To2007.block (by decide) final2007
private theorem final2008 : observeHead 2008 Rebate800OrdinaryScanReads2007To2008.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2008"

private theorem block2007 : OldProjectedBlock 2007 2008 Rebate800OrdinaryScanReads2006To2007.packed Rebate800OrdinaryScanReads2007To2008.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2007To2008.block (by decide) final2008
private theorem final2009 : observeHead 2009 Rebate800OrdinaryScanReads2008To2009.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2009"

private theorem block2008 : OldProjectedBlock 2008 2009 Rebate800OrdinaryScanReads2007To2008.packed Rebate800OrdinaryScanReads2008To2009.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2008To2009.block (by decide) final2009
private theorem final2010 : observeHead 2010 Rebate800OrdinaryScanReads2009To2010.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2010"

private theorem block2009 : OldProjectedBlock 2009 2010 Rebate800OrdinaryScanReads2008To2009.packed Rebate800OrdinaryScanReads2009To2010.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2009To2010.block (by decide) final2010
private theorem final2011 : observeHead 2011 Rebate800OrdinaryScanReads2010To2011.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2011"

private theorem block2010 : OldProjectedBlock 2010 2011 Rebate800OrdinaryScanReads2009To2010.packed Rebate800OrdinaryScanReads2010To2011.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2010To2011.block (by decide) final2011
private theorem final2012 : observeHead 2012 Rebate800OrdinaryScanReads2011To2012.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2012"

private theorem block2011 : OldProjectedBlock 2011 2012 Rebate800OrdinaryScanReads2010To2011.packed Rebate800OrdinaryScanReads2011To2012.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2011To2012.block (by decide) final2012
private theorem final2013 : observeHead 2013 Rebate800OrdinaryScanReads2012To2013.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2013"

private theorem block2012 : OldProjectedBlock 2012 2013 Rebate800OrdinaryScanReads2011To2012.packed Rebate800OrdinaryScanReads2012To2013.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2012To2013.block (by decide) final2013
private theorem final2014 : observeHead 2014 Rebate800OrdinaryScanReads2013To2014.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2014"

private theorem block2013 : OldProjectedBlock 2013 2014 Rebate800OrdinaryScanReads2012To2013.packed Rebate800OrdinaryScanReads2013To2014.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2013To2014.block (by decide) final2014
private theorem final2015 : observeHead 2015 Rebate800OrdinaryScanReads2014To2015.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2015"

private theorem block2014 : OldProjectedBlock 2014 2015 Rebate800OrdinaryScanReads2013To2014.packed Rebate800OrdinaryScanReads2014To2015.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2014To2015.block (by decide) final2015
private theorem final2016 : observeHead 2016 Rebate800OrdinaryScanReads2015To2016.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2016"

private theorem block2015 : OldProjectedBlock 2015 2016 Rebate800OrdinaryScanReads2014To2015.packed Rebate800OrdinaryScanReads2015To2016.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2015To2016.block (by decide) final2016
private theorem final2017 : observeHead 2017 Rebate800OrdinaryScanReads2016To2017.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2017"

private theorem block2016 : OldProjectedBlock 2016 2017 Rebate800OrdinaryScanReads2015To2016.packed Rebate800OrdinaryScanReads2016To2017.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2016To2017.block (by decide) final2017
private theorem final2018 : observeHead 2018 Rebate800OrdinaryScanReads2017To2018.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2018"

private theorem block2017 : OldProjectedBlock 2017 2018 Rebate800OrdinaryScanReads2016To2017.packed Rebate800OrdinaryScanReads2017To2018.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2017To2018.block (by decide) final2018
private theorem final2019 : observeHead 2019 Rebate800OrdinaryScanReads2018To2019.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2019"

private theorem block2018 : OldProjectedBlock 2018 2019 Rebate800OrdinaryScanReads2017To2018.packed Rebate800OrdinaryScanReads2018To2019.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2018To2019.block (by decide) final2019
private theorem final2020 : observeHead 2020 Rebate800OrdinaryScanReads2019To2020.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2020"

private theorem block2019 : OldProjectedBlock 2019 2020 Rebate800OrdinaryScanReads2018To2019.packed Rebate800OrdinaryScanReads2019To2020.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2019To2020.block (by decide) final2020
private theorem final2021 : observeHead 2021 Rebate800OrdinaryScanReads2020To2021.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2021"

private theorem block2020 : OldProjectedBlock 2020 2021 Rebate800OrdinaryScanReads2019To2020.packed Rebate800OrdinaryScanReads2020To2021.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2020To2021.block (by decide) final2021
private theorem final2022 : observeHead 2022 Rebate800OrdinaryScanReads2021To2022.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2022"

private theorem block2021 : OldProjectedBlock 2021 2022 Rebate800OrdinaryScanReads2020To2021.packed Rebate800OrdinaryScanReads2021To2022.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2021To2022.block (by decide) final2022
private theorem final2023 : observeHead 2023 Rebate800OrdinaryScanReads2022To2023.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2023"

private theorem block2022 : OldProjectedBlock 2022 2023 Rebate800OrdinaryScanReads2021To2022.packed Rebate800OrdinaryScanReads2022To2023.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2022To2023.block (by decide) final2023
private theorem final2024 : observeHead 2024 Rebate800OrdinaryScanReads2023To2024.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2024"

private theorem block2023 : OldProjectedBlock 2023 2024 Rebate800OrdinaryScanReads2022To2023.packed Rebate800OrdinaryScanReads2023To2024.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2023To2024.block (by decide) final2024
private theorem final2025 : observeHead 2025 Rebate800OrdinaryScanReads2024To2025.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2025"

private theorem block2024 : OldProjectedBlock 2024 2025 Rebate800OrdinaryScanReads2023To2024.packed Rebate800OrdinaryScanReads2024To2025.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2024To2025.block (by decide) final2025
private theorem final2026 : observeHead 2026 Rebate800OrdinaryScanReads2025To2026.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2026"

private theorem block2025 : OldProjectedBlock 2025 2026 Rebate800OrdinaryScanReads2024To2025.packed Rebate800OrdinaryScanReads2025To2026.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2025To2026.block (by decide) final2026
private theorem final2027 : observeHead 2027 Rebate800OrdinaryScanReads2026To2027.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2027"

private theorem block2026 : OldProjectedBlock 2026 2027 Rebate800OrdinaryScanReads2025To2026.packed Rebate800OrdinaryScanReads2026To2027.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2026To2027.block (by decide) final2027
private theorem final2028 : observeHead 2028 Rebate800OrdinaryScanReads2027To2028.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2028"

private theorem block2027 : OldProjectedBlock 2027 2028 Rebate800OrdinaryScanReads2026To2027.packed Rebate800OrdinaryScanReads2027To2028.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2027To2028.block (by decide) final2028
private theorem final2029 : observeHead 2029 Rebate800OrdinaryScanReads2028To2029.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2029"

private theorem block2028 : OldProjectedBlock 2028 2029 Rebate800OrdinaryScanReads2027To2028.packed Rebate800OrdinaryScanReads2028To2029.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2028To2029.block (by decide) final2029
private theorem final2030 : observeHead 2030 Rebate800OrdinaryScanReads2029To2030.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2030"

private theorem block2029 : OldProjectedBlock 2029 2030 Rebate800OrdinaryScanReads2028To2029.packed Rebate800OrdinaryScanReads2029To2030.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2029To2030.block (by decide) final2030
private theorem final2031 : observeHead 2031 Rebate800OrdinaryScanReads2030To2031.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2031"

private theorem block2030 : OldProjectedBlock 2030 2031 Rebate800OrdinaryScanReads2029To2030.packed Rebate800OrdinaryScanReads2030To2031.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2030To2031.block (by decide) final2031
private theorem final2032 : observeHead 2032 Rebate800OrdinaryScanReads2031To2032.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2032"

private theorem block2031 : OldProjectedBlock 2031 2032 Rebate800OrdinaryScanReads2030To2031.packed Rebate800OrdinaryScanReads2031To2032.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2031To2032.block (by decide) final2032
private theorem final2033 : observeHead 2033 Rebate800OrdinaryScanReads2032To2033.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2033"

private theorem block2032 : OldProjectedBlock 2032 2033 Rebate800OrdinaryScanReads2031To2032.packed Rebate800OrdinaryScanReads2032To2033.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2032To2033.block (by decide) final2033
private theorem final2034 : observeHead 2034 Rebate800OrdinaryScanReads2033To2034.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2034"

private theorem block2033 : OldProjectedBlock 2033 2034 Rebate800OrdinaryScanReads2032To2033.packed Rebate800OrdinaryScanReads2033To2034.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2033To2034.block (by decide) final2034
private theorem final2035 : observeHead 2035 Rebate800OrdinaryScanReads2034To2035.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2035"

private theorem block2034 : OldProjectedBlock 2034 2035 Rebate800OrdinaryScanReads2033To2034.packed Rebate800OrdinaryScanReads2034To2035.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2034To2035.block (by decide) final2035
private theorem final2036 : observeHead 2036 Rebate800OrdinaryScanReads2035To2036.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2036"

private theorem block2035 : OldProjectedBlock 2035 2036 Rebate800OrdinaryScanReads2034To2035.packed Rebate800OrdinaryScanReads2035To2036.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2035To2036.block (by decide) final2036
private theorem final2037 : observeHead 2037 Rebate800OrdinaryScanReads2036To2037.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2037"

private theorem block2036 : OldProjectedBlock 2036 2037 Rebate800OrdinaryScanReads2035To2036.packed Rebate800OrdinaryScanReads2036To2037.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2036To2037.block (by decide) final2037
private theorem final2038 : observeHead 2038 Rebate800OrdinaryScanReads2037To2038.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2038"

private theorem block2037 : OldProjectedBlock 2037 2038 Rebate800OrdinaryScanReads2036To2037.packed Rebate800OrdinaryScanReads2037To2038.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2037To2038.block (by decide) final2038
private theorem final2039 : observeHead 2039 Rebate800OrdinaryScanReads2038To2039.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2039"

private theorem block2038 : OldProjectedBlock 2038 2039 Rebate800OrdinaryScanReads2037To2038.packed Rebate800OrdinaryScanReads2038To2039.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2038To2039.block (by decide) final2039
private theorem final2040 : observeHead 2040 Rebate800OrdinaryScanReads2039To2040.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2040"

private theorem block2039 : OldProjectedBlock 2039 2040 Rebate800OrdinaryScanReads2038To2039.packed Rebate800OrdinaryScanReads2039To2040.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2039To2040.block (by decide) final2040
private theorem final2041 : observeHead 2041 Rebate800OrdinaryScanReads2040To2041.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2041"

private theorem block2040 : OldProjectedBlock 2040 2041 Rebate800OrdinaryScanReads2039To2040.packed Rebate800OrdinaryScanReads2040To2041.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2040To2041.block (by decide) final2041
private theorem final2042 : observeHead 2042 Rebate800OrdinaryScanReads2041To2042.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2042"

private theorem block2041 : OldProjectedBlock 2041 2042 Rebate800OrdinaryScanReads2040To2041.packed Rebate800OrdinaryScanReads2041To2042.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2041To2042.block (by decide) final2042
private theorem final2043 : observeHead 2043 Rebate800OrdinaryScanReads2042To2043.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2043"

private theorem block2042 : OldProjectedBlock 2042 2043 Rebate800OrdinaryScanReads2041To2042.packed Rebate800OrdinaryScanReads2042To2043.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2042To2043.block (by decide) final2043
private theorem final2044 : observeHead 2044 Rebate800OrdinaryScanReads2043To2044.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2044"

private theorem block2043 : OldProjectedBlock 2043 2044 Rebate800OrdinaryScanReads2042To2043.packed Rebate800OrdinaryScanReads2043To2044.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2043To2044.block (by decide) final2044
private theorem final2045 : observeHead 2045 Rebate800OrdinaryScanReads2044To2045.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2045"

private theorem block2044 : OldProjectedBlock 2044 2045 Rebate800OrdinaryScanReads2043To2044.packed Rebate800OrdinaryScanReads2044To2045.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2044To2045.block (by decide) final2045
private theorem final2046 : observeHead 2046 Rebate800OrdinaryScanReads2045To2046.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2046"

private theorem block2045 : OldProjectedBlock 2045 2046 Rebate800OrdinaryScanReads2044To2045.packed Rebate800OrdinaryScanReads2045To2046.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2045To2046.block (by decide) final2046
private theorem final2047 : observeHead 2047 Rebate800OrdinaryScanReads2046To2047.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2047"

private theorem block2046 : OldProjectedBlock 2046 2047 Rebate800OrdinaryScanReads2045To2046.packed Rebate800OrdinaryScanReads2046To2047.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2046To2047.block (by decide) final2047
private theorem final2048 : observeHead 2048 Rebate800OrdinaryScanReads2047To2048.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2048"

private theorem block2047 : OldProjectedBlock 2047 2048 Rebate800OrdinaryScanReads2046To2047.packed Rebate800OrdinaryScanReads2047To2048.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2047To2048.block (by decide) final2048
private theorem final2049 : observeHead 2049 Rebate800OrdinaryScanReads2048To2049.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2049"

private theorem block2048 : OldProjectedBlock 2048 2049 Rebate800OrdinaryScanReads2047To2048.packed Rebate800OrdinaryScanReads2048To2049.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2048To2049.block (by decide) final2049
private theorem final2050 : observeHead 2050 Rebate800OrdinaryScanReads2049To2050.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2050"

private theorem block2049 : OldProjectedBlock 2049 2050 Rebate800OrdinaryScanReads2048To2049.packed Rebate800OrdinaryScanReads2049To2050.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2049To2050.block (by decide) final2050
private theorem final2051 : observeHead 2051 Rebate800OrdinaryScanReads2050To2051.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2051"

private theorem block2050 : OldProjectedBlock 2050 2051 Rebate800OrdinaryScanReads2049To2050.packed Rebate800OrdinaryScanReads2050To2051.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2050To2051.block (by decide) final2051
private theorem final2052 : observeHead 2052 Rebate800OrdinaryScanReads2051To2052.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2052"

private theorem block2051 : OldProjectedBlock 2051 2052 Rebate800OrdinaryScanReads2050To2051.packed Rebate800OrdinaryScanReads2051To2052.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2051To2052.block (by decide) final2052
private theorem final2053 : observeHead 2053 Rebate800OrdinaryScanReads2052To2053.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2053"

private theorem block2052 : OldProjectedBlock 2052 2053 Rebate800OrdinaryScanReads2051To2052.packed Rebate800OrdinaryScanReads2052To2053.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2052To2053.block (by decide) final2053
private theorem final2054 : observeHead 2054 Rebate800OrdinaryScanReads2053To2054.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2054"

private theorem block2053 : OldProjectedBlock 2053 2054 Rebate800OrdinaryScanReads2052To2053.packed Rebate800OrdinaryScanReads2053To2054.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2053To2054.block (by decide) final2054
private theorem final2055 : observeHead 2055 Rebate800OrdinaryScanReads2054To2055.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2055"

private theorem block2054 : OldProjectedBlock 2054 2055 Rebate800OrdinaryScanReads2053To2054.packed Rebate800OrdinaryScanReads2054To2055.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2054To2055.block (by decide) final2055
private theorem final2056 : observeHead 2056 Rebate800OrdinaryScanReads2055To2056.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2056"

private theorem block2055 : OldProjectedBlock 2055 2056 Rebate800OrdinaryScanReads2054To2055.packed Rebate800OrdinaryScanReads2055To2056.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2055To2056.block (by decide) final2056
private theorem final2057 : observeHead 2057 Rebate800OrdinaryScanReads2056To2057.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2057"

private theorem block2056 : OldProjectedBlock 2056 2057 Rebate800OrdinaryScanReads2055To2056.packed Rebate800OrdinaryScanReads2056To2057.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2056To2057.block (by decide) final2057
private theorem final2058 : observeHead 2058 Rebate800OrdinaryScanReads2057To2058.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2058"

private theorem block2057 : OldProjectedBlock 2057 2058 Rebate800OrdinaryScanReads2056To2057.packed Rebate800OrdinaryScanReads2057To2058.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2057To2058.block (by decide) final2058
private theorem final2059 : observeHead 2059 Rebate800OrdinaryScanReads2058To2059.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2059"

private theorem block2058 : OldProjectedBlock 2058 2059 Rebate800OrdinaryScanReads2057To2058.packed Rebate800OrdinaryScanReads2058To2059.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2058To2059.block (by decide) final2059
private theorem final2060 : observeHead 2060 Rebate800OrdinaryScanReads2059To2060.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2060"

private theorem block2059 : OldProjectedBlock 2059 2060 Rebate800OrdinaryScanReads2058To2059.packed Rebate800OrdinaryScanReads2059To2060.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2059To2060.block (by decide) final2060
private theorem final2061 : observeHead 2061 Rebate800OrdinaryScanReads2060To2061.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2061"

private theorem block2060 : OldProjectedBlock 2060 2061 Rebate800OrdinaryScanReads2059To2060.packed Rebate800OrdinaryScanReads2060To2061.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2060To2061.block (by decide) final2061
private theorem final2062 : observeHead 2062 Rebate800OrdinaryScanReads2061To2062.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2062"

private theorem block2061 : OldProjectedBlock 2061 2062 Rebate800OrdinaryScanReads2060To2061.packed Rebate800OrdinaryScanReads2061To2062.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2061To2062.block (by decide) final2062
private theorem final2063 : observeHead 2063 Rebate800OrdinaryScanReads2062To2063.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2063"

private theorem block2062 : OldProjectedBlock 2062 2063 Rebate800OrdinaryScanReads2061To2062.packed Rebate800OrdinaryScanReads2062To2063.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2062To2063.block (by decide) final2063
private theorem final2064 : observeHead 2064 Rebate800OrdinaryScanReads2063To2064.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2064"

private theorem block2063 : OldProjectedBlock 2063 2064 Rebate800OrdinaryScanReads2062To2063.packed Rebate800OrdinaryScanReads2063To2064.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2063To2064.block (by decide) final2064
private theorem final2065 : observeHead 2065 Rebate800OrdinaryScanReads2064To2065.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2065"

private theorem block2064 : OldProjectedBlock 2064 2065 Rebate800OrdinaryScanReads2063To2064.packed Rebate800OrdinaryScanReads2064To2065.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2064To2065.block (by decide) final2065
private theorem final2066 : observeHead 2066 Rebate800OrdinaryScanReads2065To2066.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2066"

private theorem block2065 : OldProjectedBlock 2065 2066 Rebate800OrdinaryScanReads2064To2065.packed Rebate800OrdinaryScanReads2065To2066.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2065To2066.block (by decide) final2066
private theorem final2067 : observeHead 2067 Rebate800OrdinaryScanReads2066To2067.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2067"

private theorem block2066 : OldProjectedBlock 2066 2067 Rebate800OrdinaryScanReads2065To2066.packed Rebate800OrdinaryScanReads2066To2067.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2066To2067.block (by decide) final2067
private theorem final2068 : observeHead 2068 Rebate800OrdinaryScanReads2067To2068.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2068"

private theorem block2067 : OldProjectedBlock 2067 2068 Rebate800OrdinaryScanReads2066To2067.packed Rebate800OrdinaryScanReads2067To2068.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2067To2068.block (by decide) final2068
private theorem final2069 : observeHead 2069 Rebate800OrdinaryScanReads2068To2069.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2069"

private theorem block2068 : OldProjectedBlock 2068 2069 Rebate800OrdinaryScanReads2067To2068.packed Rebate800OrdinaryScanReads2068To2069.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2068To2069.block (by decide) final2069
private theorem final2070 : observeHead 2070 Rebate800OrdinaryScanReads2069To2070.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2070"

private theorem block2069 : OldProjectedBlock 2069 2070 Rebate800OrdinaryScanReads2068To2069.packed Rebate800OrdinaryScanReads2069To2070.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2069To2070.block (by decide) final2070
private theorem final2071 : observeHead 2071 Rebate800OrdinaryScanReads2070To2071.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2071"

private theorem block2070 : OldProjectedBlock 2070 2071 Rebate800OrdinaryScanReads2069To2070.packed Rebate800OrdinaryScanReads2070To2071.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2070To2071.block (by decide) final2071
private theorem final2072 : observeHead 2072 Rebate800OrdinaryScanReads2071To2072.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2072"

private theorem block2071 : OldProjectedBlock 2071 2072 Rebate800OrdinaryScanReads2070To2071.packed Rebate800OrdinaryScanReads2071To2072.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2071To2072.block (by decide) final2072
private theorem final2073 : observeHead 2073 Rebate800OrdinaryScanReads2072To2073.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2073"

private theorem block2072 : OldProjectedBlock 2072 2073 Rebate800OrdinaryScanReads2071To2072.packed Rebate800OrdinaryScanReads2072To2073.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2072To2073.block (by decide) final2073
private theorem final2074 : observeHead 2074 Rebate800OrdinaryScanReads2073To2074.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2074"

private theorem block2073 : OldProjectedBlock 2073 2074 Rebate800OrdinaryScanReads2072To2073.packed Rebate800OrdinaryScanReads2073To2074.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2073To2074.block (by decide) final2074
private theorem final2075 : observeHead 2075 Rebate800OrdinaryScanReads2074To2075.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2075"

private theorem block2074 : OldProjectedBlock 2074 2075 Rebate800OrdinaryScanReads2073To2074.packed Rebate800OrdinaryScanReads2074To2075.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2074To2075.block (by decide) final2075
private theorem final2076 : observeHead 2076 Rebate800OrdinaryScanReads2075To2076.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2076"

private theorem block2075 : OldProjectedBlock 2075 2076 Rebate800OrdinaryScanReads2074To2075.packed Rebate800OrdinaryScanReads2075To2076.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2075To2076.block (by decide) final2076
private theorem final2077 : observeHead 2077 Rebate800OrdinaryScanReads2076To2077.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2077"

private theorem block2076 : OldProjectedBlock 2076 2077 Rebate800OrdinaryScanReads2075To2076.packed Rebate800OrdinaryScanReads2076To2077.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2076To2077.block (by decide) final2077
private theorem final2078 : observeHead 2078 Rebate800OrdinaryScanReads2077To2078.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2078"

private theorem block2077 : OldProjectedBlock 2077 2078 Rebate800OrdinaryScanReads2076To2077.packed Rebate800OrdinaryScanReads2077To2078.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2077To2078.block (by decide) final2078
private theorem final2079 : observeHead 2079 Rebate800OrdinaryScanReads2078To2079.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2079"

private theorem block2078 : OldProjectedBlock 2078 2079 Rebate800OrdinaryScanReads2077To2078.packed Rebate800OrdinaryScanReads2078To2079.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2078To2079.block (by decide) final2079
private theorem final2080 : observeHead 2080 Rebate800OrdinaryScanReads2079To2080.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2080"

private theorem block2079 : OldProjectedBlock 2079 2080 Rebate800OrdinaryScanReads2078To2079.packed Rebate800OrdinaryScanReads2079To2080.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2079To2080.block (by decide) final2080
private theorem final2081 : observeHead 2081 Rebate800OrdinaryScanReads2080To2081.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2081"

private theorem block2080 : OldProjectedBlock 2080 2081 Rebate800OrdinaryScanReads2079To2080.packed Rebate800OrdinaryScanReads2080To2081.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2080To2081.block (by decide) final2081
private theorem final2082 : observeHead 2082 Rebate800OrdinaryScanReads2081To2082.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2082"

private theorem block2081 : OldProjectedBlock 2081 2082 Rebate800OrdinaryScanReads2080To2081.packed Rebate800OrdinaryScanReads2081To2082.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2081To2082.block (by decide) final2082
private theorem final2083 : observeHead 2083 Rebate800OrdinaryScanReads2082To2083.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2083"

private theorem block2082 : OldProjectedBlock 2082 2083 Rebate800OrdinaryScanReads2081To2082.packed Rebate800OrdinaryScanReads2082To2083.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2082To2083.block (by decide) final2083
private theorem final2084 : observeHead 2084 Rebate800OrdinaryScanReads2083To2084.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2084"

private theorem block2083 : OldProjectedBlock 2083 2084 Rebate800OrdinaryScanReads2082To2083.packed Rebate800OrdinaryScanReads2083To2084.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2083To2084.block (by decide) final2084
private theorem final2085 : observeHead 2085 Rebate800OrdinaryScanReads2084To2085.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2085"

private theorem block2084 : OldProjectedBlock 2084 2085 Rebate800OrdinaryScanReads2083To2084.packed Rebate800OrdinaryScanReads2084To2085.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2084To2085.block (by decide) final2085
private theorem final2086 : observeHead 2086 Rebate800OrdinaryScanReads2085To2086.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2086"

private theorem block2085 : OldProjectedBlock 2085 2086 Rebate800OrdinaryScanReads2084To2085.packed Rebate800OrdinaryScanReads2085To2086.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2085To2086.block (by decide) final2086
private theorem final2087 : observeHead 2087 Rebate800OrdinaryScanReads2086To2087.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2087"

private theorem block2086 : OldProjectedBlock 2086 2087 Rebate800OrdinaryScanReads2085To2086.packed Rebate800OrdinaryScanReads2086To2087.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2086To2087.block (by decide) final2087
private theorem final2088 : observeHead 2088 Rebate800OrdinaryScanReads2087To2088.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2088"

private theorem block2087 : OldProjectedBlock 2087 2088 Rebate800OrdinaryScanReads2086To2087.packed Rebate800OrdinaryScanReads2087To2088.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2087To2088.block (by decide) final2088
private theorem final2089 : observeHead 2089 Rebate800OrdinaryScanReads2088To2089.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2089"

private theorem block2088 : OldProjectedBlock 2088 2089 Rebate800OrdinaryScanReads2087To2088.packed Rebate800OrdinaryScanReads2088To2089.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2088To2089.block (by decide) final2089
private theorem final2090 : observeHead 2090 Rebate800OrdinaryScanReads2089To2090.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2090"

private theorem block2089 : OldProjectedBlock 2089 2090 Rebate800OrdinaryScanReads2088To2089.packed Rebate800OrdinaryScanReads2089To2090.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2089To2090.block (by decide) final2090
private theorem final2091 : observeHead 2091 Rebate800OrdinaryScanReads2090To2091.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2091"

private theorem block2090 : OldProjectedBlock 2090 2091 Rebate800OrdinaryScanReads2089To2090.packed Rebate800OrdinaryScanReads2090To2091.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2090To2091.block (by decide) final2091
private theorem final2092 : observeHead 2092 Rebate800OrdinaryScanReads2091To2092.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2092"

private theorem block2091 : OldProjectedBlock 2091 2092 Rebate800OrdinaryScanReads2090To2091.packed Rebate800OrdinaryScanReads2091To2092.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2091To2092.block (by decide) final2092
private theorem final2093 : observeHead 2093 Rebate800OrdinaryScanReads2092To2093.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2093"

private theorem block2092 : OldProjectedBlock 2092 2093 Rebate800OrdinaryScanReads2091To2092.packed Rebate800OrdinaryScanReads2092To2093.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2092To2093.block (by decide) final2093
private theorem final2094 : observeHead 2094 Rebate800OrdinaryScanReads2093To2094.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2094"

private theorem block2093 : OldProjectedBlock 2093 2094 Rebate800OrdinaryScanReads2092To2093.packed Rebate800OrdinaryScanReads2093To2094.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2093To2094.block (by decide) final2094
private theorem final2095 : observeHead 2095 Rebate800OrdinaryScanReads2094To2095.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2095"

private theorem block2094 : OldProjectedBlock 2094 2095 Rebate800OrdinaryScanReads2093To2094.packed Rebate800OrdinaryScanReads2094To2095.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2094To2095.block (by decide) final2095
private theorem final2096 : observeHead 2096 Rebate800OrdinaryScanReads2095To2096.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2096"

private theorem block2095 : OldProjectedBlock 2095 2096 Rebate800OrdinaryScanReads2094To2095.packed Rebate800OrdinaryScanReads2095To2096.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2095To2096.block (by decide) final2096
private theorem final2097 : observeHead 2097 Rebate800OrdinaryScanReads2096To2097.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2097"

private theorem block2096 : OldProjectedBlock 2096 2097 Rebate800OrdinaryScanReads2095To2096.packed Rebate800OrdinaryScanReads2096To2097.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2096To2097.block (by decide) final2097
private theorem final2098 : observeHead 2098 Rebate800OrdinaryScanReads2097To2098.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2098"

private theorem block2097 : OldProjectedBlock 2097 2098 Rebate800OrdinaryScanReads2096To2097.packed Rebate800OrdinaryScanReads2097To2098.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2097To2098.block (by decide) final2098
private theorem final2099 : observeHead 2099 Rebate800OrdinaryScanReads2098To2099.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2099"

private theorem block2098 : OldProjectedBlock 2098 2099 Rebate800OrdinaryScanReads2097To2098.packed Rebate800OrdinaryScanReads2098To2099.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2098To2099.block (by decide) final2099
private theorem final2100 : observeHead 2100 Rebate800OrdinaryScanReads2099To2100.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2100"

private theorem block2099 : OldProjectedBlock 2099 2100 Rebate800OrdinaryScanReads2098To2099.packed Rebate800OrdinaryScanReads2099To2100.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2099To2100.block (by decide) final2100
private theorem final2101 : observeHead 2101 Rebate800OrdinaryScanReads2100To2101.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2101"

private theorem block2100 : OldProjectedBlock 2100 2101 Rebate800OrdinaryScanReads2099To2100.packed Rebate800OrdinaryScanReads2100To2101.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2100To2101.block (by decide) final2101
private theorem final2102 : observeHead 2102 Rebate800OrdinaryScanReads2101To2102.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2102"

private theorem block2101 : OldProjectedBlock 2101 2102 Rebate800OrdinaryScanReads2100To2101.packed Rebate800OrdinaryScanReads2101To2102.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2101To2102.block (by decide) final2102
private theorem final2103 : observeHead 2103 Rebate800OrdinaryScanReads2102To2103.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2103"

private theorem block2102 : OldProjectedBlock 2102 2103 Rebate800OrdinaryScanReads2101To2102.packed Rebate800OrdinaryScanReads2102To2103.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2102To2103.block (by decide) final2103
private theorem final2104 : observeHead 2104 Rebate800OrdinaryScanReads2103To2104.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2104"

private theorem block2103 : OldProjectedBlock 2103 2104 Rebate800OrdinaryScanReads2102To2103.packed Rebate800OrdinaryScanReads2103To2104.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2103To2104.block (by decide) final2104
private theorem final2105 : observeHead 2105 Rebate800OrdinaryScanReads2104To2105.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2105"

private theorem block2104 : OldProjectedBlock 2104 2105 Rebate800OrdinaryScanReads2103To2104.packed Rebate800OrdinaryScanReads2104To2105.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2104To2105.block (by decide) final2105
private theorem final2106 : observeHead 2106 Rebate800OrdinaryScanReads2105To2106.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2106"

private theorem block2105 : OldProjectedBlock 2105 2106 Rebate800OrdinaryScanReads2104To2105.packed Rebate800OrdinaryScanReads2105To2106.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2105To2106.block (by decide) final2106
private theorem final2107 : observeHead 2107 Rebate800OrdinaryScanReads2106To2107.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2107"

private theorem block2106 : OldProjectedBlock 2106 2107 Rebate800OrdinaryScanReads2105To2106.packed Rebate800OrdinaryScanReads2106To2107.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2106To2107.block (by decide) final2107
private theorem final2108 : observeHead 2108 Rebate800OrdinaryScanReads2107To2108.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2108"

private theorem block2107 : OldProjectedBlock 2107 2108 Rebate800OrdinaryScanReads2106To2107.packed Rebate800OrdinaryScanReads2107To2108.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2107To2108.block (by decide) final2108
private theorem final2109 : observeHead 2109 Rebate800OrdinaryScanReads2108To2109.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2109"

private theorem block2108 : OldProjectedBlock 2108 2109 Rebate800OrdinaryScanReads2107To2108.packed Rebate800OrdinaryScanReads2108To2109.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2108To2109.block (by decide) final2109
private theorem final2110 : observeHead 2110 Rebate800OrdinaryScanReads2109To2110.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2110"

private theorem block2109 : OldProjectedBlock 2109 2110 Rebate800OrdinaryScanReads2108To2109.packed Rebate800OrdinaryScanReads2109To2110.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2109To2110.block (by decide) final2110
private theorem final2111 : observeHead 2111 Rebate800OrdinaryScanReads2110To2111.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2111"

private theorem block2110 : OldProjectedBlock 2110 2111 Rebate800OrdinaryScanReads2109To2110.packed Rebate800OrdinaryScanReads2110To2111.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2110To2111.block (by decide) final2111
private theorem final2112 : observeHead 2112 Rebate800OrdinaryScanReads2111To2112.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2112"

private theorem block2111 : OldProjectedBlock 2111 2112 Rebate800OrdinaryScanReads2110To2111.packed Rebate800OrdinaryScanReads2111To2112.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2111To2112.block (by decide) final2112
private theorem final2113 : observeHead 2113 Rebate800OrdinaryScanReads2112To2113.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2113"

private theorem block2112 : OldProjectedBlock 2112 2113 Rebate800OrdinaryScanReads2111To2112.packed Rebate800OrdinaryScanReads2112To2113.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2112To2113.block (by decide) final2113
private theorem final2114 : observeHead 2114 Rebate800OrdinaryScanReads2113To2114.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2114"

private theorem block2113 : OldProjectedBlock 2113 2114 Rebate800OrdinaryScanReads2112To2113.packed Rebate800OrdinaryScanReads2113To2114.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2113To2114.block (by decide) final2114
private theorem final2115 : observeHead 2115 Rebate800OrdinaryScanReads2114To2115.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2115"

private theorem block2114 : OldProjectedBlock 2114 2115 Rebate800OrdinaryScanReads2113To2114.packed Rebate800OrdinaryScanReads2114To2115.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2114To2115.block (by decide) final2115
private theorem final2116 : observeHead 2116 Rebate800OrdinaryScanReads2115To2116.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2116"

private theorem block2115 : OldProjectedBlock 2115 2116 Rebate800OrdinaryScanReads2114To2115.packed Rebate800OrdinaryScanReads2115To2116.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2115To2116.block (by decide) final2116
private theorem final2117 : observeHead 2117 Rebate800OrdinaryScanReads2116To2117.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2117"

private theorem block2116 : OldProjectedBlock 2116 2117 Rebate800OrdinaryScanReads2115To2116.packed Rebate800OrdinaryScanReads2116To2117.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2116To2117.block (by decide) final2117
private theorem final2118 : observeHead 2118 Rebate800OrdinaryScanReads2117To2118.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2118"

private theorem block2117 : OldProjectedBlock 2117 2118 Rebate800OrdinaryScanReads2116To2117.packed Rebate800OrdinaryScanReads2117To2118.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2117To2118.block (by decide) final2118
private theorem final2119 : observeHead 2119 Rebate800OrdinaryScanReads2118To2119.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2119"

private theorem block2118 : OldProjectedBlock 2118 2119 Rebate800OrdinaryScanReads2117To2118.packed Rebate800OrdinaryScanReads2118To2119.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2118To2119.block (by decide) final2119
private theorem final2120 : observeHead 2120 Rebate800OrdinaryScanReads2119To2120.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2120"

private theorem block2119 : OldProjectedBlock 2119 2120 Rebate800OrdinaryScanReads2118To2119.packed Rebate800OrdinaryScanReads2119To2120.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2119To2120.block (by decide) final2120
private theorem final2121 : observeHead 2121 Rebate800OrdinaryScanReads2120To2121.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2121"

private theorem block2120 : OldProjectedBlock 2120 2121 Rebate800OrdinaryScanReads2119To2120.packed Rebate800OrdinaryScanReads2120To2121.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2120To2121.block (by decide) final2121
private theorem final2122 : observeHead 2122 Rebate800OrdinaryScanReads2121To2122.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2122"

private theorem block2121 : OldProjectedBlock 2121 2122 Rebate800OrdinaryScanReads2120To2121.packed Rebate800OrdinaryScanReads2121To2122.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2121To2122.block (by decide) final2122
private theorem final2123 : observeHead 2123 Rebate800OrdinaryScanReads2122To2123.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2123"

private theorem block2122 : OldProjectedBlock 2122 2123 Rebate800OrdinaryScanReads2121To2122.packed Rebate800OrdinaryScanReads2122To2123.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2122To2123.block (by decide) final2123
private theorem final2124 : observeHead 2124 Rebate800OrdinaryScanReads2123To2124.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2124"

private theorem block2123 : OldProjectedBlock 2123 2124 Rebate800OrdinaryScanReads2122To2123.packed Rebate800OrdinaryScanReads2123To2124.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2123To2124.block (by decide) final2124
private theorem final2125 : observeHead 2125 Rebate800OrdinaryScanReads2124To2125.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2125"

private theorem block2124 : OldProjectedBlock 2124 2125 Rebate800OrdinaryScanReads2123To2124.packed Rebate800OrdinaryScanReads2124To2125.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2124To2125.block (by decide) final2125
private theorem final2126 : observeHead 2126 Rebate800OrdinaryScanReads2125To2126.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2126"

private theorem block2125 : OldProjectedBlock 2125 2126 Rebate800OrdinaryScanReads2124To2125.packed Rebate800OrdinaryScanReads2125To2126.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2125To2126.block (by decide) final2126
private theorem final2127 : observeHead 2127 Rebate800OrdinaryScanReads2126To2127.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2127"

private theorem block2126 : OldProjectedBlock 2126 2127 Rebate800OrdinaryScanReads2125To2126.packed Rebate800OrdinaryScanReads2126To2127.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2126To2127.block (by decide) final2127
private theorem final2128 : observeHead 2128 Rebate800OrdinaryScanReads2127To2128.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2128"

private theorem block2127 : OldProjectedBlock 2127 2128 Rebate800OrdinaryScanReads2126To2127.packed Rebate800OrdinaryScanReads2127To2128.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2127To2128.block (by decide) final2128
private theorem final2129 : observeHead 2129 Rebate800OrdinaryScanReads2128To2129.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2129"

private theorem block2128 : OldProjectedBlock 2128 2129 Rebate800OrdinaryScanReads2127To2128.packed Rebate800OrdinaryScanReads2128To2129.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2128To2129.block (by decide) final2129
private theorem final2130 : observeHead 2130 Rebate800OrdinaryScanReads2129To2130.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2130"

private theorem block2129 : OldProjectedBlock 2129 2130 Rebate800OrdinaryScanReads2128To2129.packed Rebate800OrdinaryScanReads2129To2130.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2129To2130.block (by decide) final2130
private theorem final2131 : observeHead 2131 Rebate800OrdinaryScanReads2130To2131.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2131"

private theorem block2130 : OldProjectedBlock 2130 2131 Rebate800OrdinaryScanReads2129To2130.packed Rebate800OrdinaryScanReads2130To2131.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2130To2131.block (by decide) final2131
private theorem final2132 : observeHead 2132 Rebate800OrdinaryScanReads2131To2132.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2132"

private theorem block2131 : OldProjectedBlock 2131 2132 Rebate800OrdinaryScanReads2130To2131.packed Rebate800OrdinaryScanReads2131To2132.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2131To2132.block (by decide) final2132
private theorem final2133 : observeHead 2133 Rebate800OrdinaryScanReads2132To2133.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2133"

private theorem block2132 : OldProjectedBlock 2132 2133 Rebate800OrdinaryScanReads2131To2132.packed Rebate800OrdinaryScanReads2132To2133.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2132To2133.block (by decide) final2133
private theorem final2134 : observeHead 2134 Rebate800OrdinaryScanReads2133To2134.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2134"

private theorem block2133 : OldProjectedBlock 2133 2134 Rebate800OrdinaryScanReads2132To2133.packed Rebate800OrdinaryScanReads2133To2134.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2133To2134.block (by decide) final2134
private theorem final2135 : observeHead 2135 Rebate800OrdinaryScanReads2134To2135.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2135"

private theorem block2134 : OldProjectedBlock 2134 2135 Rebate800OrdinaryScanReads2133To2134.packed Rebate800OrdinaryScanReads2134To2135.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2134To2135.block (by decide) final2135
private theorem final2136 : observeHead 2136 Rebate800OrdinaryScanReads2135To2136.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2136"

private theorem block2135 : OldProjectedBlock 2135 2136 Rebate800OrdinaryScanReads2134To2135.packed Rebate800OrdinaryScanReads2135To2136.packed observeHead :=
  OldProjectedBlock.one Rebate800OrdinaryScanReads2135To2136.block (by decide) final2136
private theorem final2138 : observeHead 2138 Rebate800OrdinaryScanPackedHeadReads2136To2138.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2138"

private def recipe2137 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2137.overrides,Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2137.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2137.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2137.fullRuns⟩

private def recipe2138 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2138.overrides,Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2138.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2138.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2136To2138.Stage2138.fullRuns⟩

private theorem middle2137 :
    (archivedHeadStep 2136 Rebate800OrdinaryScanReads2135To2136.packed recipe2137).any (observeHead 2137)=true :=
  lateStockEq% "Archived affine projection 2137"

private theorem block2136 : OldProjectedBlock 2136 2138 Rebate800OrdinaryScanReads2135To2136.packed Rebate800OrdinaryScanPackedHeadReads2136To2138.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2136To2138.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2136To2138.reads 2136 Rebate800OrdinaryScanReads2135To2136.packed
      [recipe2137,recipe2138]=some Rebate800OrdinaryScanPackedHeadReads2136To2138.packed from Rebate800OrdinaryScanPackedHeadReads2136To2138.checked)
    middle2137 final2138
private theorem final2140 : observeHead 2140 Rebate800OrdinaryScanPackedHeadReads2138To2140.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2140"

private def recipe2139 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2139.overrides,Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2139.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2139.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2139.fullRuns⟩

private def recipe2140 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2140.overrides,Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2140.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2140.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2138To2140.Stage2140.fullRuns⟩

private theorem middle2139 :
    (archivedHeadStep 2138 Rebate800OrdinaryScanPackedHeadReads2136To2138.packed recipe2139).any (observeHead 2139)=true :=
  lateStockEq% "Archived affine projection 2139"

private theorem block2138 : OldProjectedBlock 2138 2140 Rebate800OrdinaryScanPackedHeadReads2136To2138.packed Rebate800OrdinaryScanPackedHeadReads2138To2140.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2138To2140.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2138To2140.reads 2138 Rebate800OrdinaryScanPackedHeadReads2136To2138.packed
      [recipe2139,recipe2140]=some Rebate800OrdinaryScanPackedHeadReads2138To2140.packed from Rebate800OrdinaryScanPackedHeadReads2138To2140.checked)
    middle2139 final2140
private theorem final2142 : observeHead 2142 Rebate800OrdinaryScanPackedHeadReads2140To2142.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2142"

private def recipe2141 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2141.overrides,Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2141.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2141.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2141.fullRuns⟩

private def recipe2142 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2142.overrides,Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2142.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2142.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2140To2142.Stage2142.fullRuns⟩

private theorem middle2141 :
    (archivedHeadStep 2140 Rebate800OrdinaryScanPackedHeadReads2138To2140.packed recipe2141).any (observeHead 2141)=true :=
  lateStockEq% "Archived affine projection 2141"

private theorem block2140 : OldProjectedBlock 2140 2142 Rebate800OrdinaryScanPackedHeadReads2138To2140.packed Rebate800OrdinaryScanPackedHeadReads2140To2142.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2140To2142.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2140To2142.reads 2140 Rebate800OrdinaryScanPackedHeadReads2138To2140.packed
      [recipe2141,recipe2142]=some Rebate800OrdinaryScanPackedHeadReads2140To2142.packed from Rebate800OrdinaryScanPackedHeadReads2140To2142.checked)
    middle2141 final2142
private theorem final2144 : observeHead 2144 Rebate800OrdinaryScanPackedHeadReads2142To2144.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2144"

private def recipe2143 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2143.overrides,Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2143.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2143.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2143.fullRuns⟩

private def recipe2144 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2144.overrides,Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2144.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2144.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2142To2144.Stage2144.fullRuns⟩

private theorem middle2143 :
    (archivedHeadStep 2142 Rebate800OrdinaryScanPackedHeadReads2140To2142.packed recipe2143).any (observeHead 2143)=true :=
  lateStockEq% "Archived affine projection 2143"

private theorem block2142 : OldProjectedBlock 2142 2144 Rebate800OrdinaryScanPackedHeadReads2140To2142.packed Rebate800OrdinaryScanPackedHeadReads2142To2144.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2142To2144.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2142To2144.reads 2142 Rebate800OrdinaryScanPackedHeadReads2140To2142.packed
      [recipe2143,recipe2144]=some Rebate800OrdinaryScanPackedHeadReads2142To2144.packed from Rebate800OrdinaryScanPackedHeadReads2142To2144.checked)
    middle2143 final2144
private theorem final2146 : observeHead 2146 Rebate800OrdinaryScanPackedHeadReads2144To2146.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2146"

private def recipe2145 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2145.overrides,Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2145.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2145.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2145.fullRuns⟩

private def recipe2146 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2146.overrides,Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2146.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2146.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2144To2146.Stage2146.fullRuns⟩

private theorem middle2145 :
    (archivedHeadStep 2144 Rebate800OrdinaryScanPackedHeadReads2142To2144.packed recipe2145).any (observeHead 2145)=true :=
  lateStockEq% "Archived affine projection 2145"

private theorem block2144 : OldProjectedBlock 2144 2146 Rebate800OrdinaryScanPackedHeadReads2142To2144.packed Rebate800OrdinaryScanPackedHeadReads2144To2146.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2144To2146.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2144To2146.reads 2144 Rebate800OrdinaryScanPackedHeadReads2142To2144.packed
      [recipe2145,recipe2146]=some Rebate800OrdinaryScanPackedHeadReads2144To2146.packed from Rebate800OrdinaryScanPackedHeadReads2144To2146.checked)
    middle2145 final2146
private theorem final2148 : observeHead 2148 Rebate800OrdinaryScanPackedHeadReads2146To2148.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2148"

private def recipe2147 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2147.overrides,Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2147.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2147.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2147.fullRuns⟩

private def recipe2148 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2148.overrides,Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2148.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2148.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2146To2148.Stage2148.fullRuns⟩

private theorem middle2147 :
    (archivedHeadStep 2146 Rebate800OrdinaryScanPackedHeadReads2144To2146.packed recipe2147).any (observeHead 2147)=true :=
  lateStockEq% "Archived affine projection 2147"

private theorem block2146 : OldProjectedBlock 2146 2148 Rebate800OrdinaryScanPackedHeadReads2144To2146.packed Rebate800OrdinaryScanPackedHeadReads2146To2148.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2146To2148.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2146To2148.reads 2146 Rebate800OrdinaryScanPackedHeadReads2144To2146.packed
      [recipe2147,recipe2148]=some Rebate800OrdinaryScanPackedHeadReads2146To2148.packed from Rebate800OrdinaryScanPackedHeadReads2146To2148.checked)
    middle2147 final2148
private theorem final2150 : observeHead 2150 Rebate800OrdinaryScanPackedHeadReads2148To2150.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2150"

private def recipe2149 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2149.overrides,Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2149.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2149.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2149.fullRuns⟩

private def recipe2150 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2150.overrides,Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2150.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2150.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2148To2150.Stage2150.fullRuns⟩

private theorem middle2149 :
    (archivedHeadStep 2148 Rebate800OrdinaryScanPackedHeadReads2146To2148.packed recipe2149).any (observeHead 2149)=true :=
  lateStockEq% "Archived affine projection 2149"

private theorem block2148 : OldProjectedBlock 2148 2150 Rebate800OrdinaryScanPackedHeadReads2146To2148.packed Rebate800OrdinaryScanPackedHeadReads2148To2150.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2148To2150.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2148To2150.reads 2148 Rebate800OrdinaryScanPackedHeadReads2146To2148.packed
      [recipe2149,recipe2150]=some Rebate800OrdinaryScanPackedHeadReads2148To2150.packed from Rebate800OrdinaryScanPackedHeadReads2148To2150.checked)
    middle2149 final2150
private theorem final2152 : observeHead 2152 Rebate800OrdinaryScanPackedHeadReads2150To2152.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2152"

private def recipe2151 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2151.overrides,Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2151.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2151.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2151.fullRuns⟩

private def recipe2152 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2152.overrides,Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2152.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2152.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2150To2152.Stage2152.fullRuns⟩

private theorem middle2151 :
    (archivedHeadStep 2150 Rebate800OrdinaryScanPackedHeadReads2148To2150.packed recipe2151).any (observeHead 2151)=true :=
  lateStockEq% "Archived affine projection 2151"

private theorem block2150 : OldProjectedBlock 2150 2152 Rebate800OrdinaryScanPackedHeadReads2148To2150.packed Rebate800OrdinaryScanPackedHeadReads2150To2152.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2150To2152.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2150To2152.reads 2150 Rebate800OrdinaryScanPackedHeadReads2148To2150.packed
      [recipe2151,recipe2152]=some Rebate800OrdinaryScanPackedHeadReads2150To2152.packed from Rebate800OrdinaryScanPackedHeadReads2150To2152.checked)
    middle2151 final2152
private theorem final2154 : observeHead 2154 Rebate800OrdinaryScanPackedHeadReads2152To2154.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2154"

private def recipe2153 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2153.overrides,Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2153.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2153.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2153.fullRuns⟩

private def recipe2154 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2154.overrides,Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2154.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2154.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2152To2154.Stage2154.fullRuns⟩

private theorem middle2153 :
    (archivedHeadStep 2152 Rebate800OrdinaryScanPackedHeadReads2150To2152.packed recipe2153).any (observeHead 2153)=true :=
  lateStockEq% "Archived affine projection 2153"

private theorem block2152 : OldProjectedBlock 2152 2154 Rebate800OrdinaryScanPackedHeadReads2150To2152.packed Rebate800OrdinaryScanPackedHeadReads2152To2154.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2152To2154.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2152To2154.reads 2152 Rebate800OrdinaryScanPackedHeadReads2150To2152.packed
      [recipe2153,recipe2154]=some Rebate800OrdinaryScanPackedHeadReads2152To2154.packed from Rebate800OrdinaryScanPackedHeadReads2152To2154.checked)
    middle2153 final2154
private theorem final2156 : observeHead 2156 Rebate800OrdinaryScanPackedHeadReads2154To2156.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2156"

private def recipe2155 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2155.overrides,Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2155.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2155.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2155.fullRuns⟩

private def recipe2156 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2156.overrides,Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2156.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2156.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2154To2156.Stage2156.fullRuns⟩

private theorem middle2155 :
    (archivedHeadStep 2154 Rebate800OrdinaryScanPackedHeadReads2152To2154.packed recipe2155).any (observeHead 2155)=true :=
  lateStockEq% "Archived affine projection 2155"

private theorem block2154 : OldProjectedBlock 2154 2156 Rebate800OrdinaryScanPackedHeadReads2152To2154.packed Rebate800OrdinaryScanPackedHeadReads2154To2156.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2154To2156.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2154To2156.reads 2154 Rebate800OrdinaryScanPackedHeadReads2152To2154.packed
      [recipe2155,recipe2156]=some Rebate800OrdinaryScanPackedHeadReads2154To2156.packed from Rebate800OrdinaryScanPackedHeadReads2154To2156.checked)
    middle2155 final2156
private theorem final2158 : observeHead 2158 Rebate800OrdinaryScanPackedHeadReads2156To2158.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2158"

private def recipe2157 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2157.overrides,Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2157.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2157.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2157.fullRuns⟩

private def recipe2158 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2158.overrides,Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2158.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2158.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2156To2158.Stage2158.fullRuns⟩

private theorem middle2157 :
    (archivedHeadStep 2156 Rebate800OrdinaryScanPackedHeadReads2154To2156.packed recipe2157).any (observeHead 2157)=true :=
  lateStockEq% "Archived affine projection 2157"

private theorem block2156 : OldProjectedBlock 2156 2158 Rebate800OrdinaryScanPackedHeadReads2154To2156.packed Rebate800OrdinaryScanPackedHeadReads2156To2158.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2156To2158.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2156To2158.reads 2156 Rebate800OrdinaryScanPackedHeadReads2154To2156.packed
      [recipe2157,recipe2158]=some Rebate800OrdinaryScanPackedHeadReads2156To2158.packed from Rebate800OrdinaryScanPackedHeadReads2156To2158.checked)
    middle2157 final2158
private theorem final2160 : observeHead 2160 Rebate800OrdinaryScanPackedHeadReads2158To2160.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2160"

private def recipe2159 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2159.overrides,Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2159.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2159.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2159.fullRuns⟩

private def recipe2160 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2160.overrides,Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2160.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2160.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2158To2160.Stage2160.fullRuns⟩

private theorem middle2159 :
    (archivedHeadStep 2158 Rebate800OrdinaryScanPackedHeadReads2156To2158.packed recipe2159).any (observeHead 2159)=true :=
  lateStockEq% "Archived affine projection 2159"

private theorem block2158 : OldProjectedBlock 2158 2160 Rebate800OrdinaryScanPackedHeadReads2156To2158.packed Rebate800OrdinaryScanPackedHeadReads2158To2160.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2158To2160.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2158To2160.reads 2158 Rebate800OrdinaryScanPackedHeadReads2156To2158.packed
      [recipe2159,recipe2160]=some Rebate800OrdinaryScanPackedHeadReads2158To2160.packed from Rebate800OrdinaryScanPackedHeadReads2158To2160.checked)
    middle2159 final2160
private theorem final2162 : observeHead 2162 Rebate800OrdinaryScanPackedHeadReads2160To2162.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2162"

private def recipe2161 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2161.overrides,Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2161.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2161.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2161.fullRuns⟩

private def recipe2162 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2162.overrides,Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2162.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2162.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2160To2162.Stage2162.fullRuns⟩

private theorem middle2161 :
    (archivedHeadStep 2160 Rebate800OrdinaryScanPackedHeadReads2158To2160.packed recipe2161).any (observeHead 2161)=true :=
  lateStockEq% "Archived affine projection 2161"

private theorem block2160 : OldProjectedBlock 2160 2162 Rebate800OrdinaryScanPackedHeadReads2158To2160.packed Rebate800OrdinaryScanPackedHeadReads2160To2162.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2160To2162.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2160To2162.reads 2160 Rebate800OrdinaryScanPackedHeadReads2158To2160.packed
      [recipe2161,recipe2162]=some Rebate800OrdinaryScanPackedHeadReads2160To2162.packed from Rebate800OrdinaryScanPackedHeadReads2160To2162.checked)
    middle2161 final2162
private theorem final2164 : observeHead 2164 Rebate800OrdinaryScanPackedHeadReads2162To2164.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2164"

private def recipe2163 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2163.overrides,Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2163.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2163.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2163.fullRuns⟩

private def recipe2164 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2164.overrides,Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2164.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2164.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2162To2164.Stage2164.fullRuns⟩

private theorem middle2163 :
    (archivedHeadStep 2162 Rebate800OrdinaryScanPackedHeadReads2160To2162.packed recipe2163).any (observeHead 2163)=true :=
  lateStockEq% "Archived affine projection 2163"

private theorem block2162 : OldProjectedBlock 2162 2164 Rebate800OrdinaryScanPackedHeadReads2160To2162.packed Rebate800OrdinaryScanPackedHeadReads2162To2164.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2162To2164.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2162To2164.reads 2162 Rebate800OrdinaryScanPackedHeadReads2160To2162.packed
      [recipe2163,recipe2164]=some Rebate800OrdinaryScanPackedHeadReads2162To2164.packed from Rebate800OrdinaryScanPackedHeadReads2162To2164.checked)
    middle2163 final2164
private theorem final2166 : observeHead 2166 Rebate800OrdinaryScanPackedHeadReads2164To2166.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2166"

private def recipe2165 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2165.overrides,Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2165.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2165.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2165.fullRuns⟩

private def recipe2166 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2166.overrides,Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2166.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2166.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2164To2166.Stage2166.fullRuns⟩

private theorem middle2165 :
    (archivedHeadStep 2164 Rebate800OrdinaryScanPackedHeadReads2162To2164.packed recipe2165).any (observeHead 2165)=true :=
  lateStockEq% "Archived affine projection 2165"

private theorem block2164 : OldProjectedBlock 2164 2166 Rebate800OrdinaryScanPackedHeadReads2162To2164.packed Rebate800OrdinaryScanPackedHeadReads2164To2166.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2164To2166.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2164To2166.reads 2164 Rebate800OrdinaryScanPackedHeadReads2162To2164.packed
      [recipe2165,recipe2166]=some Rebate800OrdinaryScanPackedHeadReads2164To2166.packed from Rebate800OrdinaryScanPackedHeadReads2164To2166.checked)
    middle2165 final2166
private theorem final2168 : observeHead 2168 Rebate800OrdinaryScanPackedHeadReads2166To2168.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2168"

private def recipe2167 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2167.overrides,Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2167.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2167.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2167.fullRuns⟩

private def recipe2168 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2168.overrides,Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2168.pieces⟩,Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2168.quadraticRuns⟩,Rebate800OrdinaryScanPackedHeadReads2166To2168.Stage2168.fullRuns⟩

private theorem middle2167 :
    (archivedHeadStep 2166 Rebate800OrdinaryScanPackedHeadReads2164To2166.packed recipe2167).any (observeHead 2167)=true :=
  lateStockEq% "Archived affine projection 2167"

private theorem block2166 : OldProjectedBlock 2166 2168 Rebate800OrdinaryScanPackedHeadReads2164To2166.packed Rebate800OrdinaryScanPackedHeadReads2166To2168.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanPackedHeadReads2166To2168.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanPackedHeadReads2166To2168.reads 2166 Rebate800OrdinaryScanPackedHeadReads2164To2166.packed
      [recipe2167,recipe2168]=some Rebate800OrdinaryScanPackedHeadReads2166To2168.packed from Rebate800OrdinaryScanPackedHeadReads2166To2168.checked)
    middle2167 final2168
private theorem final2170 : observeHead 2170 Rebate800OrdinaryScanReads2168To2170.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2170"

private def recipe2169 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2168To2170.Stage2169.overrides,Rebate800OrdinaryScanReads2168To2170.Stage2169.pieces⟩,Rebate800OrdinaryScanReads2168To2170.Stage2169.quadraticRuns⟩,Rebate800OrdinaryScanReads2168To2170.Stage2169.fullRuns⟩

private def recipe2170 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2168To2170.Stage2170.overrides,Rebate800OrdinaryScanReads2168To2170.Stage2170.pieces⟩,Rebate800OrdinaryScanReads2168To2170.Stage2170.quadraticRuns⟩,Rebate800OrdinaryScanReads2168To2170.Stage2170.fullRuns⟩

private theorem middle2169 :
    (archivedHeadStep 2168 Rebate800OrdinaryScanPackedHeadReads2166To2168.packed recipe2169).any (observeHead 2169)=true :=
  lateStockEq% "Archived affine projection 2169"

private theorem block2168 : OldProjectedBlock 2168 2170 Rebate800OrdinaryScanPackedHeadReads2166To2168.packed Rebate800OrdinaryScanReads2168To2170.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2168To2170.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2168To2170.reads 2168 Rebate800OrdinaryScanPackedHeadReads2166To2168.packed
      [recipe2169,recipe2170]=some Rebate800OrdinaryScanReads2168To2170.packed from Rebate800OrdinaryScanReads2168To2170.checked)
    middle2169 final2170
private theorem final2172 : observeHead 2172 Rebate800OrdinaryScanReads2170To2172.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2172"

private def recipe2171 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2170To2172.Stage2171.overrides,Rebate800OrdinaryScanReads2170To2172.Stage2171.pieces⟩,Rebate800OrdinaryScanReads2170To2172.Stage2171.quadraticRuns⟩,Rebate800OrdinaryScanReads2170To2172.Stage2171.fullRuns⟩

private def recipe2172 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2170To2172.Stage2172.overrides,Rebate800OrdinaryScanReads2170To2172.Stage2172.pieces⟩,Rebate800OrdinaryScanReads2170To2172.Stage2172.quadraticRuns⟩,Rebate800OrdinaryScanReads2170To2172.Stage2172.fullRuns⟩

private theorem middle2171 :
    (archivedHeadStep 2170 Rebate800OrdinaryScanReads2168To2170.packed recipe2171).any (observeHead 2171)=true :=
  lateStockEq% "Archived affine projection 2171"

private theorem block2170 : OldProjectedBlock 2170 2172 Rebate800OrdinaryScanReads2168To2170.packed Rebate800OrdinaryScanReads2170To2172.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2170To2172.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2170To2172.reads 2170 Rebate800OrdinaryScanReads2168To2170.packed
      [recipe2171,recipe2172]=some Rebate800OrdinaryScanReads2170To2172.packed from Rebate800OrdinaryScanReads2170To2172.checked)
    middle2171 final2172
private theorem final2174 : observeHead 2174 Rebate800OrdinaryScanReads2172To2174.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2174"

private def recipe2173 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2172To2174.Stage2173.overrides,Rebate800OrdinaryScanReads2172To2174.Stage2173.pieces⟩,Rebate800OrdinaryScanReads2172To2174.Stage2173.quadraticRuns⟩,Rebate800OrdinaryScanReads2172To2174.Stage2173.fullRuns⟩

private def recipe2174 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2172To2174.Stage2174.overrides,Rebate800OrdinaryScanReads2172To2174.Stage2174.pieces⟩,Rebate800OrdinaryScanReads2172To2174.Stage2174.quadraticRuns⟩,Rebate800OrdinaryScanReads2172To2174.Stage2174.fullRuns⟩

private theorem middle2173 :
    (archivedHeadStep 2172 Rebate800OrdinaryScanReads2170To2172.packed recipe2173).any (observeHead 2173)=true :=
  lateStockEq% "Archived affine projection 2173"

private theorem block2172 : OldProjectedBlock 2172 2174 Rebate800OrdinaryScanReads2170To2172.packed Rebate800OrdinaryScanReads2172To2174.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2172To2174.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2172To2174.reads 2172 Rebate800OrdinaryScanReads2170To2172.packed
      [recipe2173,recipe2174]=some Rebate800OrdinaryScanReads2172To2174.packed from Rebate800OrdinaryScanReads2172To2174.checked)
    middle2173 final2174
private theorem final2176 : observeHead 2176 Rebate800OrdinaryScanReads2174To2176.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2176"

private def recipe2175 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2174To2176.Stage2175.overrides,Rebate800OrdinaryScanReads2174To2176.Stage2175.pieces⟩,Rebate800OrdinaryScanReads2174To2176.Stage2175.quadraticRuns⟩,Rebate800OrdinaryScanReads2174To2176.Stage2175.fullRuns⟩

private def recipe2176 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2174To2176.Stage2176.overrides,Rebate800OrdinaryScanReads2174To2176.Stage2176.pieces⟩,Rebate800OrdinaryScanReads2174To2176.Stage2176.quadraticRuns⟩,Rebate800OrdinaryScanReads2174To2176.Stage2176.fullRuns⟩

private theorem middle2175 :
    (archivedHeadStep 2174 Rebate800OrdinaryScanReads2172To2174.packed recipe2175).any (observeHead 2175)=true :=
  lateStockEq% "Archived affine projection 2175"

private theorem block2174 : OldProjectedBlock 2174 2176 Rebate800OrdinaryScanReads2172To2174.packed Rebate800OrdinaryScanReads2174To2176.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2174To2176.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2174To2176.reads 2174 Rebate800OrdinaryScanReads2172To2174.packed
      [recipe2175,recipe2176]=some Rebate800OrdinaryScanReads2174To2176.packed from Rebate800OrdinaryScanReads2174To2176.checked)
    middle2175 final2176
private theorem final2178 : observeHead 2178 Rebate800OrdinaryScanReads2176To2178.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2178"

private def recipe2177 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2176To2178.Stage2177.overrides,Rebate800OrdinaryScanReads2176To2178.Stage2177.pieces⟩,Rebate800OrdinaryScanReads2176To2178.Stage2177.quadraticRuns⟩,Rebate800OrdinaryScanReads2176To2178.Stage2177.fullRuns⟩

private def recipe2178 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2176To2178.Stage2178.overrides,Rebate800OrdinaryScanReads2176To2178.Stage2178.pieces⟩,Rebate800OrdinaryScanReads2176To2178.Stage2178.quadraticRuns⟩,Rebate800OrdinaryScanReads2176To2178.Stage2178.fullRuns⟩

private theorem middle2177 :
    (archivedHeadStep 2176 Rebate800OrdinaryScanReads2174To2176.packed recipe2177).any (observeHead 2177)=true :=
  lateStockEq% "Archived affine projection 2177"

private theorem block2176 : OldProjectedBlock 2176 2178 Rebate800OrdinaryScanReads2174To2176.packed Rebate800OrdinaryScanReads2176To2178.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2176To2178.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2176To2178.reads 2176 Rebate800OrdinaryScanReads2174To2176.packed
      [recipe2177,recipe2178]=some Rebate800OrdinaryScanReads2176To2178.packed from Rebate800OrdinaryScanReads2176To2178.checked)
    middle2177 final2178
private theorem final2180 : observeHead 2180 Rebate800OrdinaryScanReads2178To2180.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2180"

private def recipe2179 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2178To2180.Stage2179.overrides,Rebate800OrdinaryScanReads2178To2180.Stage2179.pieces⟩,Rebate800OrdinaryScanReads2178To2180.Stage2179.quadraticRuns⟩,Rebate800OrdinaryScanReads2178To2180.Stage2179.fullRuns⟩

private def recipe2180 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2178To2180.Stage2180.overrides,Rebate800OrdinaryScanReads2178To2180.Stage2180.pieces⟩,Rebate800OrdinaryScanReads2178To2180.Stage2180.quadraticRuns⟩,Rebate800OrdinaryScanReads2178To2180.Stage2180.fullRuns⟩

private theorem middle2179 :
    (archivedHeadStep 2178 Rebate800OrdinaryScanReads2176To2178.packed recipe2179).any (observeHead 2179)=true :=
  lateStockEq% "Archived affine projection 2179"

private theorem block2178 : OldProjectedBlock 2178 2180 Rebate800OrdinaryScanReads2176To2178.packed Rebate800OrdinaryScanReads2178To2180.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2178To2180.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2178To2180.reads 2178 Rebate800OrdinaryScanReads2176To2178.packed
      [recipe2179,recipe2180]=some Rebate800OrdinaryScanReads2178To2180.packed from Rebate800OrdinaryScanReads2178To2180.checked)
    middle2179 final2180
private theorem final2182 : observeHead 2182 Rebate800OrdinaryScanReads2180To2182.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2182"

private def recipe2181 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2180To2182.Stage2181.overrides,Rebate800OrdinaryScanReads2180To2182.Stage2181.pieces⟩,Rebate800OrdinaryScanReads2180To2182.Stage2181.quadraticRuns⟩,Rebate800OrdinaryScanReads2180To2182.Stage2181.fullRuns⟩

private def recipe2182 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2180To2182.Stage2182.overrides,Rebate800OrdinaryScanReads2180To2182.Stage2182.pieces⟩,Rebate800OrdinaryScanReads2180To2182.Stage2182.quadraticRuns⟩,Rebate800OrdinaryScanReads2180To2182.Stage2182.fullRuns⟩

private theorem middle2181 :
    (archivedHeadStep 2180 Rebate800OrdinaryScanReads2178To2180.packed recipe2181).any (observeHead 2181)=true :=
  lateStockEq% "Archived affine projection 2181"

private theorem block2180 : OldProjectedBlock 2180 2182 Rebate800OrdinaryScanReads2178To2180.packed Rebate800OrdinaryScanReads2180To2182.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2180To2182.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2180To2182.reads 2180 Rebate800OrdinaryScanReads2178To2180.packed
      [recipe2181,recipe2182]=some Rebate800OrdinaryScanReads2180To2182.packed from Rebate800OrdinaryScanReads2180To2182.checked)
    middle2181 final2182
private theorem final2184 : observeHead 2184 Rebate800OrdinaryScanReads2182To2184.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2184"

private def recipe2183 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2182To2184.Stage2183.overrides,Rebate800OrdinaryScanReads2182To2184.Stage2183.pieces⟩,Rebate800OrdinaryScanReads2182To2184.Stage2183.quadraticRuns⟩,Rebate800OrdinaryScanReads2182To2184.Stage2183.fullRuns⟩

private def recipe2184 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2182To2184.Stage2184.overrides,Rebate800OrdinaryScanReads2182To2184.Stage2184.pieces⟩,Rebate800OrdinaryScanReads2182To2184.Stage2184.quadraticRuns⟩,Rebate800OrdinaryScanReads2182To2184.Stage2184.fullRuns⟩

private theorem middle2183 :
    (archivedHeadStep 2182 Rebate800OrdinaryScanReads2180To2182.packed recipe2183).any (observeHead 2183)=true :=
  lateStockEq% "Archived affine projection 2183"

private theorem block2182 : OldProjectedBlock 2182 2184 Rebate800OrdinaryScanReads2180To2182.packed Rebate800OrdinaryScanReads2182To2184.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2182To2184.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2182To2184.reads 2182 Rebate800OrdinaryScanReads2180To2182.packed
      [recipe2183,recipe2184]=some Rebate800OrdinaryScanReads2182To2184.packed from Rebate800OrdinaryScanReads2182To2184.checked)
    middle2183 final2184
private theorem final2186 : observeHead 2186 Rebate800OrdinaryScanReads2184To2186.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2186"

private def recipe2185 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2184To2186.Stage2185.overrides,Rebate800OrdinaryScanReads2184To2186.Stage2185.pieces⟩,Rebate800OrdinaryScanReads2184To2186.Stage2185.quadraticRuns⟩,Rebate800OrdinaryScanReads2184To2186.Stage2185.fullRuns⟩

private def recipe2186 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2184To2186.Stage2186.overrides,Rebate800OrdinaryScanReads2184To2186.Stage2186.pieces⟩,Rebate800OrdinaryScanReads2184To2186.Stage2186.quadraticRuns⟩,Rebate800OrdinaryScanReads2184To2186.Stage2186.fullRuns⟩

private theorem middle2185 :
    (archivedHeadStep 2184 Rebate800OrdinaryScanReads2182To2184.packed recipe2185).any (observeHead 2185)=true :=
  lateStockEq% "Archived affine projection 2185"

private theorem block2184 : OldProjectedBlock 2184 2186 Rebate800OrdinaryScanReads2182To2184.packed Rebate800OrdinaryScanReads2184To2186.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2184To2186.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2184To2186.reads 2184 Rebate800OrdinaryScanReads2182To2184.packed
      [recipe2185,recipe2186]=some Rebate800OrdinaryScanReads2184To2186.packed from Rebate800OrdinaryScanReads2184To2186.checked)
    middle2185 final2186
private theorem final2188 : observeHead 2188 Rebate800OrdinaryScanReads2186To2188.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2188"

private def recipe2187 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2186To2188.Stage2187.overrides,Rebate800OrdinaryScanReads2186To2188.Stage2187.pieces⟩,Rebate800OrdinaryScanReads2186To2188.Stage2187.quadraticRuns⟩,Rebate800OrdinaryScanReads2186To2188.Stage2187.fullRuns⟩

private def recipe2188 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2186To2188.Stage2188.overrides,Rebate800OrdinaryScanReads2186To2188.Stage2188.pieces⟩,Rebate800OrdinaryScanReads2186To2188.Stage2188.quadraticRuns⟩,Rebate800OrdinaryScanReads2186To2188.Stage2188.fullRuns⟩

private theorem middle2187 :
    (archivedHeadStep 2186 Rebate800OrdinaryScanReads2184To2186.packed recipe2187).any (observeHead 2187)=true :=
  lateStockEq% "Archived affine projection 2187"

private theorem block2186 : OldProjectedBlock 2186 2188 Rebate800OrdinaryScanReads2184To2186.packed Rebate800OrdinaryScanReads2186To2188.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2186To2188.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2186To2188.reads 2186 Rebate800OrdinaryScanReads2184To2186.packed
      [recipe2187,recipe2188]=some Rebate800OrdinaryScanReads2186To2188.packed from Rebate800OrdinaryScanReads2186To2188.checked)
    middle2187 final2188
private theorem final2190 : observeHead 2190 Rebate800OrdinaryScanReads2188To2190.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2190"

private def recipe2189 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2188To2190.Stage2189.overrides,Rebate800OrdinaryScanReads2188To2190.Stage2189.pieces⟩,Rebate800OrdinaryScanReads2188To2190.Stage2189.quadraticRuns⟩,Rebate800OrdinaryScanReads2188To2190.Stage2189.fullRuns⟩

private def recipe2190 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2188To2190.Stage2190.overrides,Rebate800OrdinaryScanReads2188To2190.Stage2190.pieces⟩,Rebate800OrdinaryScanReads2188To2190.Stage2190.quadraticRuns⟩,Rebate800OrdinaryScanReads2188To2190.Stage2190.fullRuns⟩

private theorem middle2189 :
    (archivedHeadStep 2188 Rebate800OrdinaryScanReads2186To2188.packed recipe2189).any (observeHead 2189)=true :=
  lateStockEq% "Archived affine projection 2189"

private theorem block2188 : OldProjectedBlock 2188 2190 Rebate800OrdinaryScanReads2186To2188.packed Rebate800OrdinaryScanReads2188To2190.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2188To2190.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2188To2190.reads 2188 Rebate800OrdinaryScanReads2186To2188.packed
      [recipe2189,recipe2190]=some Rebate800OrdinaryScanReads2188To2190.packed from Rebate800OrdinaryScanReads2188To2190.checked)
    middle2189 final2190
private theorem final2192 : observeHead 2192 Rebate800OrdinaryScanReads2190To2192.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2192"

private def recipe2191 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2190To2192.Stage2191.overrides,Rebate800OrdinaryScanReads2190To2192.Stage2191.pieces⟩,Rebate800OrdinaryScanReads2190To2192.Stage2191.quadraticRuns⟩,Rebate800OrdinaryScanReads2190To2192.Stage2191.fullRuns⟩

private def recipe2192 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2190To2192.Stage2192.overrides,Rebate800OrdinaryScanReads2190To2192.Stage2192.pieces⟩,Rebate800OrdinaryScanReads2190To2192.Stage2192.quadraticRuns⟩,Rebate800OrdinaryScanReads2190To2192.Stage2192.fullRuns⟩

private theorem middle2191 :
    (archivedHeadStep 2190 Rebate800OrdinaryScanReads2188To2190.packed recipe2191).any (observeHead 2191)=true :=
  lateStockEq% "Archived affine projection 2191"

private theorem block2190 : OldProjectedBlock 2190 2192 Rebate800OrdinaryScanReads2188To2190.packed Rebate800OrdinaryScanReads2190To2192.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2190To2192.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2190To2192.reads 2190 Rebate800OrdinaryScanReads2188To2190.packed
      [recipe2191,recipe2192]=some Rebate800OrdinaryScanReads2190To2192.packed from Rebate800OrdinaryScanReads2190To2192.checked)
    middle2191 final2192
private theorem final2194 : observeHead 2194 Rebate800OrdinaryScanReads2192To2194.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2194"

private def recipe2193 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2192To2194.Stage2193.overrides,Rebate800OrdinaryScanReads2192To2194.Stage2193.pieces⟩,Rebate800OrdinaryScanReads2192To2194.Stage2193.quadraticRuns⟩,Rebate800OrdinaryScanReads2192To2194.Stage2193.fullRuns⟩

private def recipe2194 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2192To2194.Stage2194.overrides,Rebate800OrdinaryScanReads2192To2194.Stage2194.pieces⟩,Rebate800OrdinaryScanReads2192To2194.Stage2194.quadraticRuns⟩,Rebate800OrdinaryScanReads2192To2194.Stage2194.fullRuns⟩

private theorem middle2193 :
    (archivedHeadStep 2192 Rebate800OrdinaryScanReads2190To2192.packed recipe2193).any (observeHead 2193)=true :=
  lateStockEq% "Archived affine projection 2193"

private theorem block2192 : OldProjectedBlock 2192 2194 Rebate800OrdinaryScanReads2190To2192.packed Rebate800OrdinaryScanReads2192To2194.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2192To2194.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2192To2194.reads 2192 Rebate800OrdinaryScanReads2190To2192.packed
      [recipe2193,recipe2194]=some Rebate800OrdinaryScanReads2192To2194.packed from Rebate800OrdinaryScanReads2192To2194.checked)
    middle2193 final2194
private theorem final2196 : observeHead 2196 Rebate800OrdinaryScanReads2194To2196.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2196"

private def recipe2195 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2194To2196.Stage2195.overrides,Rebate800OrdinaryScanReads2194To2196.Stage2195.pieces⟩,Rebate800OrdinaryScanReads2194To2196.Stage2195.quadraticRuns⟩,Rebate800OrdinaryScanReads2194To2196.Stage2195.fullRuns⟩

private def recipe2196 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2194To2196.Stage2196.overrides,Rebate800OrdinaryScanReads2194To2196.Stage2196.pieces⟩,Rebate800OrdinaryScanReads2194To2196.Stage2196.quadraticRuns⟩,Rebate800OrdinaryScanReads2194To2196.Stage2196.fullRuns⟩

private theorem middle2195 :
    (archivedHeadStep 2194 Rebate800OrdinaryScanReads2192To2194.packed recipe2195).any (observeHead 2195)=true :=
  lateStockEq% "Archived affine projection 2195"

private theorem block2194 : OldProjectedBlock 2194 2196 Rebate800OrdinaryScanReads2192To2194.packed Rebate800OrdinaryScanReads2194To2196.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2194To2196.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2194To2196.reads 2194 Rebate800OrdinaryScanReads2192To2194.packed
      [recipe2195,recipe2196]=some Rebate800OrdinaryScanReads2194To2196.packed from Rebate800OrdinaryScanReads2194To2196.checked)
    middle2195 final2196
private theorem final2198 : observeHead 2198 Rebate800OrdinaryScanReads2196To2198.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2198"

private def recipe2197 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2196To2198.Stage2197.overrides,Rebate800OrdinaryScanReads2196To2198.Stage2197.pieces⟩,Rebate800OrdinaryScanReads2196To2198.Stage2197.quadraticRuns⟩,Rebate800OrdinaryScanReads2196To2198.Stage2197.fullRuns⟩

private def recipe2198 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2196To2198.Stage2198.overrides,Rebate800OrdinaryScanReads2196To2198.Stage2198.pieces⟩,Rebate800OrdinaryScanReads2196To2198.Stage2198.quadraticRuns⟩,Rebate800OrdinaryScanReads2196To2198.Stage2198.fullRuns⟩

private theorem middle2197 :
    (archivedHeadStep 2196 Rebate800OrdinaryScanReads2194To2196.packed recipe2197).any (observeHead 2197)=true :=
  lateStockEq% "Archived affine projection 2197"

private theorem block2196 : OldProjectedBlock 2196 2198 Rebate800OrdinaryScanReads2194To2196.packed Rebate800OrdinaryScanReads2196To2198.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2196To2198.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2196To2198.reads 2196 Rebate800OrdinaryScanReads2194To2196.packed
      [recipe2197,recipe2198]=some Rebate800OrdinaryScanReads2196To2198.packed from Rebate800OrdinaryScanReads2196To2198.checked)
    middle2197 final2198
private theorem final2200 : observeHead 2200 Rebate800OrdinaryScanReads2198To2200.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2200"

private def recipe2199 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2198To2200.Stage2199.overrides,Rebate800OrdinaryScanReads2198To2200.Stage2199.pieces⟩,Rebate800OrdinaryScanReads2198To2200.Stage2199.quadraticRuns⟩,Rebate800OrdinaryScanReads2198To2200.Stage2199.fullRuns⟩

private def recipe2200 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2198To2200.Stage2200.overrides,Rebate800OrdinaryScanReads2198To2200.Stage2200.pieces⟩,Rebate800OrdinaryScanReads2198To2200.Stage2200.quadraticRuns⟩,Rebate800OrdinaryScanReads2198To2200.Stage2200.fullRuns⟩

private theorem middle2199 :
    (archivedHeadStep 2198 Rebate800OrdinaryScanReads2196To2198.packed recipe2199).any (observeHead 2199)=true :=
  lateStockEq% "Archived affine projection 2199"

private theorem block2198 : OldProjectedBlock 2198 2200 Rebate800OrdinaryScanReads2196To2198.packed Rebate800OrdinaryScanReads2198To2200.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2198To2200.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2198To2200.reads 2198 Rebate800OrdinaryScanReads2196To2198.packed
      [recipe2199,recipe2200]=some Rebate800OrdinaryScanReads2198To2200.packed from Rebate800OrdinaryScanReads2198To2200.checked)
    middle2199 final2200
private theorem final2202 : observeHead 2202 Rebate800OrdinaryScanReads2200To2202.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2202"

private def recipe2201 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2200To2202.Stage2201.overrides,Rebate800OrdinaryScanReads2200To2202.Stage2201.pieces⟩,Rebate800OrdinaryScanReads2200To2202.Stage2201.quadraticRuns⟩,Rebate800OrdinaryScanReads2200To2202.Stage2201.fullRuns⟩

private def recipe2202 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2200To2202.Stage2202.overrides,Rebate800OrdinaryScanReads2200To2202.Stage2202.pieces⟩,Rebate800OrdinaryScanReads2200To2202.Stage2202.quadraticRuns⟩,Rebate800OrdinaryScanReads2200To2202.Stage2202.fullRuns⟩

private theorem middle2201 :
    (archivedHeadStep 2200 Rebate800OrdinaryScanReads2198To2200.packed recipe2201).any (observeHead 2201)=true :=
  lateStockEq% "Archived affine projection 2201"

private theorem block2200 : OldProjectedBlock 2200 2202 Rebate800OrdinaryScanReads2198To2200.packed Rebate800OrdinaryScanReads2200To2202.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2200To2202.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2200To2202.reads 2200 Rebate800OrdinaryScanReads2198To2200.packed
      [recipe2201,recipe2202]=some Rebate800OrdinaryScanReads2200To2202.packed from Rebate800OrdinaryScanReads2200To2202.checked)
    middle2201 final2202
private theorem final2204 : observeHead 2204 Rebate800OrdinaryScanReads2202To2204.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2204"

private def recipe2203 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2202To2204.Stage2203.overrides,Rebate800OrdinaryScanReads2202To2204.Stage2203.pieces⟩,Rebate800OrdinaryScanReads2202To2204.Stage2203.quadraticRuns⟩,Rebate800OrdinaryScanReads2202To2204.Stage2203.fullRuns⟩

private def recipe2204 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2202To2204.Stage2204.overrides,Rebate800OrdinaryScanReads2202To2204.Stage2204.pieces⟩,Rebate800OrdinaryScanReads2202To2204.Stage2204.quadraticRuns⟩,Rebate800OrdinaryScanReads2202To2204.Stage2204.fullRuns⟩

private theorem middle2203 :
    (archivedHeadStep 2202 Rebate800OrdinaryScanReads2200To2202.packed recipe2203).any (observeHead 2203)=true :=
  lateStockEq% "Archived affine projection 2203"

private theorem block2202 : OldProjectedBlock 2202 2204 Rebate800OrdinaryScanReads2200To2202.packed Rebate800OrdinaryScanReads2202To2204.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2202To2204.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2202To2204.reads 2202 Rebate800OrdinaryScanReads2200To2202.packed
      [recipe2203,recipe2204]=some Rebate800OrdinaryScanReads2202To2204.packed from Rebate800OrdinaryScanReads2202To2204.checked)
    middle2203 final2204
private theorem final2206 : observeHead 2206 Rebate800OrdinaryScanReads2204To2206.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2206"

private def recipe2205 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2204To2206.Stage2205.overrides,Rebate800OrdinaryScanReads2204To2206.Stage2205.pieces⟩,Rebate800OrdinaryScanReads2204To2206.Stage2205.quadraticRuns⟩,Rebate800OrdinaryScanReads2204To2206.Stage2205.fullRuns⟩

private def recipe2206 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2204To2206.Stage2206.overrides,Rebate800OrdinaryScanReads2204To2206.Stage2206.pieces⟩,Rebate800OrdinaryScanReads2204To2206.Stage2206.quadraticRuns⟩,Rebate800OrdinaryScanReads2204To2206.Stage2206.fullRuns⟩

private theorem middle2205 :
    (archivedHeadStep 2204 Rebate800OrdinaryScanReads2202To2204.packed recipe2205).any (observeHead 2205)=true :=
  lateStockEq% "Archived affine projection 2205"

private theorem block2204 : OldProjectedBlock 2204 2206 Rebate800OrdinaryScanReads2202To2204.packed Rebate800OrdinaryScanReads2204To2206.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2204To2206.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2204To2206.reads 2204 Rebate800OrdinaryScanReads2202To2204.packed
      [recipe2205,recipe2206]=some Rebate800OrdinaryScanReads2204To2206.packed from Rebate800OrdinaryScanReads2204To2206.checked)
    middle2205 final2206
private theorem final2208 : observeHead 2208 Rebate800OrdinaryScanReads2206To2208.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2208"

private def recipe2207 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2206To2208.Stage2207.overrides,Rebate800OrdinaryScanReads2206To2208.Stage2207.pieces⟩,Rebate800OrdinaryScanReads2206To2208.Stage2207.quadraticRuns⟩,Rebate800OrdinaryScanReads2206To2208.Stage2207.fullRuns⟩

private def recipe2208 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2206To2208.Stage2208.overrides,Rebate800OrdinaryScanReads2206To2208.Stage2208.pieces⟩,Rebate800OrdinaryScanReads2206To2208.Stage2208.quadraticRuns⟩,Rebate800OrdinaryScanReads2206To2208.Stage2208.fullRuns⟩

private theorem middle2207 :
    (archivedHeadStep 2206 Rebate800OrdinaryScanReads2204To2206.packed recipe2207).any (observeHead 2207)=true :=
  lateStockEq% "Archived affine projection 2207"

private theorem block2206 : OldProjectedBlock 2206 2208 Rebate800OrdinaryScanReads2204To2206.packed Rebate800OrdinaryScanReads2206To2208.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2206To2208.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2206To2208.reads 2206 Rebate800OrdinaryScanReads2204To2206.packed
      [recipe2207,recipe2208]=some Rebate800OrdinaryScanReads2206To2208.packed from Rebate800OrdinaryScanReads2206To2208.checked)
    middle2207 final2208
private theorem final2210 : observeHead 2210 Rebate800OrdinaryScanReads2208To2210.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2210"

private def recipe2209 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2208To2210.Stage2209.overrides,Rebate800OrdinaryScanReads2208To2210.Stage2209.pieces⟩,Rebate800OrdinaryScanReads2208To2210.Stage2209.quadraticRuns⟩,Rebate800OrdinaryScanReads2208To2210.Stage2209.fullRuns⟩

private def recipe2210 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2208To2210.Stage2210.overrides,Rebate800OrdinaryScanReads2208To2210.Stage2210.pieces⟩,Rebate800OrdinaryScanReads2208To2210.Stage2210.quadraticRuns⟩,Rebate800OrdinaryScanReads2208To2210.Stage2210.fullRuns⟩

private theorem middle2209 :
    (archivedHeadStep 2208 Rebate800OrdinaryScanReads2206To2208.packed recipe2209).any (observeHead 2209)=true :=
  lateStockEq% "Archived affine projection 2209"

private theorem block2208 : OldProjectedBlock 2208 2210 Rebate800OrdinaryScanReads2206To2208.packed Rebate800OrdinaryScanReads2208To2210.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2208To2210.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2208To2210.reads 2208 Rebate800OrdinaryScanReads2206To2208.packed
      [recipe2209,recipe2210]=some Rebate800OrdinaryScanReads2208To2210.packed from Rebate800OrdinaryScanReads2208To2210.checked)
    middle2209 final2210
private theorem final2212 : observeHead 2212 Rebate800OrdinaryScanReads2210To2212.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2212"

private def recipe2211 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2210To2212.Stage2211.overrides,Rebate800OrdinaryScanReads2210To2212.Stage2211.pieces⟩,Rebate800OrdinaryScanReads2210To2212.Stage2211.quadraticRuns⟩,Rebate800OrdinaryScanReads2210To2212.Stage2211.fullRuns⟩

private def recipe2212 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2210To2212.Stage2212.overrides,Rebate800OrdinaryScanReads2210To2212.Stage2212.pieces⟩,Rebate800OrdinaryScanReads2210To2212.Stage2212.quadraticRuns⟩,Rebate800OrdinaryScanReads2210To2212.Stage2212.fullRuns⟩

private theorem middle2211 :
    (archivedHeadStep 2210 Rebate800OrdinaryScanReads2208To2210.packed recipe2211).any (observeHead 2211)=true :=
  lateStockEq% "Archived affine projection 2211"

private theorem block2210 : OldProjectedBlock 2210 2212 Rebate800OrdinaryScanReads2208To2210.packed Rebate800OrdinaryScanReads2210To2212.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2210To2212.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2210To2212.reads 2210 Rebate800OrdinaryScanReads2208To2210.packed
      [recipe2211,recipe2212]=some Rebate800OrdinaryScanReads2210To2212.packed from Rebate800OrdinaryScanReads2210To2212.checked)
    middle2211 final2212
private theorem final2214 : observeHead 2214 Rebate800OrdinaryScanReads2212To2214.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2214"

private def recipe2213 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2212To2214.Stage2213.overrides,Rebate800OrdinaryScanReads2212To2214.Stage2213.pieces⟩,Rebate800OrdinaryScanReads2212To2214.Stage2213.quadraticRuns⟩,Rebate800OrdinaryScanReads2212To2214.Stage2213.fullRuns⟩

private def recipe2214 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2212To2214.Stage2214.overrides,Rebate800OrdinaryScanReads2212To2214.Stage2214.pieces⟩,Rebate800OrdinaryScanReads2212To2214.Stage2214.quadraticRuns⟩,Rebate800OrdinaryScanReads2212To2214.Stage2214.fullRuns⟩

private theorem middle2213 :
    (archivedHeadStep 2212 Rebate800OrdinaryScanReads2210To2212.packed recipe2213).any (observeHead 2213)=true :=
  lateStockEq% "Archived affine projection 2213"

private theorem block2212 : OldProjectedBlock 2212 2214 Rebate800OrdinaryScanReads2210To2212.packed Rebate800OrdinaryScanReads2212To2214.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2212To2214.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2212To2214.reads 2212 Rebate800OrdinaryScanReads2210To2212.packed
      [recipe2213,recipe2214]=some Rebate800OrdinaryScanReads2212To2214.packed from Rebate800OrdinaryScanReads2212To2214.checked)
    middle2213 final2214
private theorem final2216 : observeHead 2216 Rebate800OrdinaryScanReads2214To2216.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2216"

private def recipe2215 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2214To2216.Stage2215.overrides,Rebate800OrdinaryScanReads2214To2216.Stage2215.pieces⟩,Rebate800OrdinaryScanReads2214To2216.Stage2215.quadraticRuns⟩,Rebate800OrdinaryScanReads2214To2216.Stage2215.fullRuns⟩

private def recipe2216 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2214To2216.Stage2216.overrides,Rebate800OrdinaryScanReads2214To2216.Stage2216.pieces⟩,Rebate800OrdinaryScanReads2214To2216.Stage2216.quadraticRuns⟩,Rebate800OrdinaryScanReads2214To2216.Stage2216.fullRuns⟩

private theorem middle2215 :
    (archivedHeadStep 2214 Rebate800OrdinaryScanReads2212To2214.packed recipe2215).any (observeHead 2215)=true :=
  lateStockEq% "Archived affine projection 2215"

private theorem block2214 : OldProjectedBlock 2214 2216 Rebate800OrdinaryScanReads2212To2214.packed Rebate800OrdinaryScanReads2214To2216.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2214To2216.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2214To2216.reads 2214 Rebate800OrdinaryScanReads2212To2214.packed
      [recipe2215,recipe2216]=some Rebate800OrdinaryScanReads2214To2216.packed from Rebate800OrdinaryScanReads2214To2216.checked)
    middle2215 final2216
private theorem final2218 : observeHead 2218 Rebate800OrdinaryScanReads2216To2218.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2218"

private def recipe2217 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2216To2218.Stage2217.overrides,Rebate800OrdinaryScanReads2216To2218.Stage2217.pieces⟩,Rebate800OrdinaryScanReads2216To2218.Stage2217.quadraticRuns⟩,Rebate800OrdinaryScanReads2216To2218.Stage2217.fullRuns⟩

private def recipe2218 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2216To2218.Stage2218.overrides,Rebate800OrdinaryScanReads2216To2218.Stage2218.pieces⟩,Rebate800OrdinaryScanReads2216To2218.Stage2218.quadraticRuns⟩,Rebate800OrdinaryScanReads2216To2218.Stage2218.fullRuns⟩

private theorem middle2217 :
    (archivedHeadStep 2216 Rebate800OrdinaryScanReads2214To2216.packed recipe2217).any (observeHead 2217)=true :=
  lateStockEq% "Archived affine projection 2217"

private theorem block2216 : OldProjectedBlock 2216 2218 Rebate800OrdinaryScanReads2214To2216.packed Rebate800OrdinaryScanReads2216To2218.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2216To2218.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2216To2218.reads 2216 Rebate800OrdinaryScanReads2214To2216.packed
      [recipe2217,recipe2218]=some Rebate800OrdinaryScanReads2216To2218.packed from Rebate800OrdinaryScanReads2216To2218.checked)
    middle2217 final2218
private theorem final2220 : observeHead 2220 Rebate800OrdinaryScanReads2218To2220.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2220"

private def recipe2219 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2218To2220.Stage2219.overrides,Rebate800OrdinaryScanReads2218To2220.Stage2219.pieces⟩,Rebate800OrdinaryScanReads2218To2220.Stage2219.quadraticRuns⟩,Rebate800OrdinaryScanReads2218To2220.Stage2219.fullRuns⟩

private def recipe2220 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2218To2220.Stage2220.overrides,Rebate800OrdinaryScanReads2218To2220.Stage2220.pieces⟩,Rebate800OrdinaryScanReads2218To2220.Stage2220.quadraticRuns⟩,Rebate800OrdinaryScanReads2218To2220.Stage2220.fullRuns⟩

private theorem middle2219 :
    (archivedHeadStep 2218 Rebate800OrdinaryScanReads2216To2218.packed recipe2219).any (observeHead 2219)=true :=
  lateStockEq% "Archived affine projection 2219"

private theorem block2218 : OldProjectedBlock 2218 2220 Rebate800OrdinaryScanReads2216To2218.packed Rebate800OrdinaryScanReads2218To2220.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2218To2220.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2218To2220.reads 2218 Rebate800OrdinaryScanReads2216To2218.packed
      [recipe2219,recipe2220]=some Rebate800OrdinaryScanReads2218To2220.packed from Rebate800OrdinaryScanReads2218To2220.checked)
    middle2219 final2220
private theorem final2222 : observeHead 2222 Rebate800OrdinaryScanReads2220To2222.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2222"

private def recipe2221 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2220To2222.Stage2221.overrides,Rebate800OrdinaryScanReads2220To2222.Stage2221.pieces⟩,Rebate800OrdinaryScanReads2220To2222.Stage2221.quadraticRuns⟩,Rebate800OrdinaryScanReads2220To2222.Stage2221.fullRuns⟩

private def recipe2222 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2220To2222.Stage2222.overrides,Rebate800OrdinaryScanReads2220To2222.Stage2222.pieces⟩,Rebate800OrdinaryScanReads2220To2222.Stage2222.quadraticRuns⟩,Rebate800OrdinaryScanReads2220To2222.Stage2222.fullRuns⟩

private theorem middle2221 :
    (archivedHeadStep 2220 Rebate800OrdinaryScanReads2218To2220.packed recipe2221).any (observeHead 2221)=true :=
  lateStockEq% "Archived affine projection 2221"

private theorem block2220 : OldProjectedBlock 2220 2222 Rebate800OrdinaryScanReads2218To2220.packed Rebate800OrdinaryScanReads2220To2222.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2220To2222.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2220To2222.reads 2220 Rebate800OrdinaryScanReads2218To2220.packed
      [recipe2221,recipe2222]=some Rebate800OrdinaryScanReads2220To2222.packed from Rebate800OrdinaryScanReads2220To2222.checked)
    middle2221 final2222
private theorem final2224 : observeHead 2224 Rebate800OrdinaryScanReads2222To2224.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2224"

private def recipe2223 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2222To2224.Stage2223.overrides,Rebate800OrdinaryScanReads2222To2224.Stage2223.pieces⟩,Rebate800OrdinaryScanReads2222To2224.Stage2223.quadraticRuns⟩,Rebate800OrdinaryScanReads2222To2224.Stage2223.fullRuns⟩

private def recipe2224 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2222To2224.Stage2224.overrides,Rebate800OrdinaryScanReads2222To2224.Stage2224.pieces⟩,Rebate800OrdinaryScanReads2222To2224.Stage2224.quadraticRuns⟩,Rebate800OrdinaryScanReads2222To2224.Stage2224.fullRuns⟩

private theorem middle2223 :
    (archivedHeadStep 2222 Rebate800OrdinaryScanReads2220To2222.packed recipe2223).any (observeHead 2223)=true :=
  lateStockEq% "Archived affine projection 2223"

private theorem block2222 : OldProjectedBlock 2222 2224 Rebate800OrdinaryScanReads2220To2222.packed Rebate800OrdinaryScanReads2222To2224.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2222To2224.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2222To2224.reads 2222 Rebate800OrdinaryScanReads2220To2222.packed
      [recipe2223,recipe2224]=some Rebate800OrdinaryScanReads2222To2224.packed from Rebate800OrdinaryScanReads2222To2224.checked)
    middle2223 final2224
private theorem final2226 : observeHead 2226 Rebate800OrdinaryScanReads2224To2226.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2226"

private def recipe2225 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2224To2226.Stage2225.overrides,Rebate800OrdinaryScanReads2224To2226.Stage2225.pieces⟩,Rebate800OrdinaryScanReads2224To2226.Stage2225.quadraticRuns⟩,Rebate800OrdinaryScanReads2224To2226.Stage2225.fullRuns⟩

private def recipe2226 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2224To2226.Stage2226.overrides,Rebate800OrdinaryScanReads2224To2226.Stage2226.pieces⟩,Rebate800OrdinaryScanReads2224To2226.Stage2226.quadraticRuns⟩,Rebate800OrdinaryScanReads2224To2226.Stage2226.fullRuns⟩

private theorem middle2225 :
    (archivedHeadStep 2224 Rebate800OrdinaryScanReads2222To2224.packed recipe2225).any (observeHead 2225)=true :=
  lateStockEq% "Archived affine projection 2225"

private theorem block2224 : OldProjectedBlock 2224 2226 Rebate800OrdinaryScanReads2222To2224.packed Rebate800OrdinaryScanReads2224To2226.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2224To2226.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2224To2226.reads 2224 Rebate800OrdinaryScanReads2222To2224.packed
      [recipe2225,recipe2226]=some Rebate800OrdinaryScanReads2224To2226.packed from Rebate800OrdinaryScanReads2224To2226.checked)
    middle2225 final2226
private theorem final2228 : observeHead 2228 Rebate800OrdinaryScanReads2226To2228.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2228"

private def recipe2227 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2226To2228.Stage2227.overrides,Rebate800OrdinaryScanReads2226To2228.Stage2227.pieces⟩,Rebate800OrdinaryScanReads2226To2228.Stage2227.quadraticRuns⟩,Rebate800OrdinaryScanReads2226To2228.Stage2227.fullRuns⟩

private def recipe2228 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2226To2228.Stage2228.overrides,Rebate800OrdinaryScanReads2226To2228.Stage2228.pieces⟩,Rebate800OrdinaryScanReads2226To2228.Stage2228.quadraticRuns⟩,Rebate800OrdinaryScanReads2226To2228.Stage2228.fullRuns⟩

private theorem middle2227 :
    (archivedHeadStep 2226 Rebate800OrdinaryScanReads2224To2226.packed recipe2227).any (observeHead 2227)=true :=
  lateStockEq% "Archived affine projection 2227"

private theorem block2226 : OldProjectedBlock 2226 2228 Rebate800OrdinaryScanReads2224To2226.packed Rebate800OrdinaryScanReads2226To2228.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2226To2228.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2226To2228.reads 2226 Rebate800OrdinaryScanReads2224To2226.packed
      [recipe2227,recipe2228]=some Rebate800OrdinaryScanReads2226To2228.packed from Rebate800OrdinaryScanReads2226To2228.checked)
    middle2227 final2228
private theorem final2230 : observeHead 2230 Rebate800OrdinaryScanReads2228To2230.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2230"

private def recipe2229 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2228To2230.Stage2229.overrides,Rebate800OrdinaryScanReads2228To2230.Stage2229.pieces⟩,Rebate800OrdinaryScanReads2228To2230.Stage2229.quadraticRuns⟩,Rebate800OrdinaryScanReads2228To2230.Stage2229.fullRuns⟩

private def recipe2230 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2228To2230.Stage2230.overrides,Rebate800OrdinaryScanReads2228To2230.Stage2230.pieces⟩,Rebate800OrdinaryScanReads2228To2230.Stage2230.quadraticRuns⟩,Rebate800OrdinaryScanReads2228To2230.Stage2230.fullRuns⟩

private theorem middle2229 :
    (archivedHeadStep 2228 Rebate800OrdinaryScanReads2226To2228.packed recipe2229).any (observeHead 2229)=true :=
  lateStockEq% "Archived affine projection 2229"

private theorem block2228 : OldProjectedBlock 2228 2230 Rebate800OrdinaryScanReads2226To2228.packed Rebate800OrdinaryScanReads2228To2230.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2228To2230.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2228To2230.reads 2228 Rebate800OrdinaryScanReads2226To2228.packed
      [recipe2229,recipe2230]=some Rebate800OrdinaryScanReads2228To2230.packed from Rebate800OrdinaryScanReads2228To2230.checked)
    middle2229 final2230
private theorem final2232 : observeHead 2232 Rebate800OrdinaryScanReads2230To2232.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2232"

private def recipe2231 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2230To2232.Stage2231.overrides,Rebate800OrdinaryScanReads2230To2232.Stage2231.pieces⟩,Rebate800OrdinaryScanReads2230To2232.Stage2231.quadraticRuns⟩,Rebate800OrdinaryScanReads2230To2232.Stage2231.fullRuns⟩

private def recipe2232 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2230To2232.Stage2232.overrides,Rebate800OrdinaryScanReads2230To2232.Stage2232.pieces⟩,Rebate800OrdinaryScanReads2230To2232.Stage2232.quadraticRuns⟩,Rebate800OrdinaryScanReads2230To2232.Stage2232.fullRuns⟩

private theorem middle2231 :
    (archivedHeadStep 2230 Rebate800OrdinaryScanReads2228To2230.packed recipe2231).any (observeHead 2231)=true :=
  lateStockEq% "Archived affine projection 2231"

private theorem block2230 : OldProjectedBlock 2230 2232 Rebate800OrdinaryScanReads2228To2230.packed Rebate800OrdinaryScanReads2230To2232.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2230To2232.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2230To2232.reads 2230 Rebate800OrdinaryScanReads2228To2230.packed
      [recipe2231,recipe2232]=some Rebate800OrdinaryScanReads2230To2232.packed from Rebate800OrdinaryScanReads2230To2232.checked)
    middle2231 final2232
private theorem final2234 : observeHead 2234 Rebate800OrdinaryScanReads2232To2234.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2234"

private def recipe2233 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2232To2234.Stage2233.overrides,Rebate800OrdinaryScanReads2232To2234.Stage2233.pieces⟩,Rebate800OrdinaryScanReads2232To2234.Stage2233.quadraticRuns⟩,Rebate800OrdinaryScanReads2232To2234.Stage2233.fullRuns⟩

private def recipe2234 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2232To2234.Stage2234.overrides,Rebate800OrdinaryScanReads2232To2234.Stage2234.pieces⟩,Rebate800OrdinaryScanReads2232To2234.Stage2234.quadraticRuns⟩,Rebate800OrdinaryScanReads2232To2234.Stage2234.fullRuns⟩

private theorem middle2233 :
    (archivedHeadStep 2232 Rebate800OrdinaryScanReads2230To2232.packed recipe2233).any (observeHead 2233)=true :=
  lateStockEq% "Archived affine projection 2233"

private theorem block2232 : OldProjectedBlock 2232 2234 Rebate800OrdinaryScanReads2230To2232.packed Rebate800OrdinaryScanReads2232To2234.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2232To2234.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2232To2234.reads 2232 Rebate800OrdinaryScanReads2230To2232.packed
      [recipe2233,recipe2234]=some Rebate800OrdinaryScanReads2232To2234.packed from Rebate800OrdinaryScanReads2232To2234.checked)
    middle2233 final2234
private theorem final2236 : observeHead 2236 Rebate800OrdinaryScanReads2234To2236.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2236"

private def recipe2235 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2234To2236.Stage2235.overrides,Rebate800OrdinaryScanReads2234To2236.Stage2235.pieces⟩,Rebate800OrdinaryScanReads2234To2236.Stage2235.quadraticRuns⟩,Rebate800OrdinaryScanReads2234To2236.Stage2235.fullRuns⟩

private def recipe2236 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2234To2236.Stage2236.overrides,Rebate800OrdinaryScanReads2234To2236.Stage2236.pieces⟩,Rebate800OrdinaryScanReads2234To2236.Stage2236.quadraticRuns⟩,Rebate800OrdinaryScanReads2234To2236.Stage2236.fullRuns⟩

private theorem middle2235 :
    (archivedHeadStep 2234 Rebate800OrdinaryScanReads2232To2234.packed recipe2235).any (observeHead 2235)=true :=
  lateStockEq% "Archived affine projection 2235"

private theorem block2234 : OldProjectedBlock 2234 2236 Rebate800OrdinaryScanReads2232To2234.packed Rebate800OrdinaryScanReads2234To2236.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2234To2236.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2234To2236.reads 2234 Rebate800OrdinaryScanReads2232To2234.packed
      [recipe2235,recipe2236]=some Rebate800OrdinaryScanReads2234To2236.packed from Rebate800OrdinaryScanReads2234To2236.checked)
    middle2235 final2236
private theorem final2238 : observeHead 2238 Rebate800OrdinaryScanReads2236To2238.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2238"

private def recipe2237 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2236To2238.Stage2237.overrides,Rebate800OrdinaryScanReads2236To2238.Stage2237.pieces⟩,Rebate800OrdinaryScanReads2236To2238.Stage2237.quadraticRuns⟩,Rebate800OrdinaryScanReads2236To2238.Stage2237.fullRuns⟩

private def recipe2238 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2236To2238.Stage2238.overrides,Rebate800OrdinaryScanReads2236To2238.Stage2238.pieces⟩,Rebate800OrdinaryScanReads2236To2238.Stage2238.quadraticRuns⟩,Rebate800OrdinaryScanReads2236To2238.Stage2238.fullRuns⟩

private theorem middle2237 :
    (archivedHeadStep 2236 Rebate800OrdinaryScanReads2234To2236.packed recipe2237).any (observeHead 2237)=true :=
  lateStockEq% "Archived affine projection 2237"

private theorem block2236 : OldProjectedBlock 2236 2238 Rebate800OrdinaryScanReads2234To2236.packed Rebate800OrdinaryScanReads2236To2238.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2236To2238.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2236To2238.reads 2236 Rebate800OrdinaryScanReads2234To2236.packed
      [recipe2237,recipe2238]=some Rebate800OrdinaryScanReads2236To2238.packed from Rebate800OrdinaryScanReads2236To2238.checked)
    middle2237 final2238
private theorem final2240 : observeHead 2240 Rebate800OrdinaryScanReads2238To2240.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2240"

private def recipe2239 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2238To2240.Stage2239.overrides,Rebate800OrdinaryScanReads2238To2240.Stage2239.pieces⟩,Rebate800OrdinaryScanReads2238To2240.Stage2239.quadraticRuns⟩,Rebate800OrdinaryScanReads2238To2240.Stage2239.fullRuns⟩

private def recipe2240 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2238To2240.Stage2240.overrides,Rebate800OrdinaryScanReads2238To2240.Stage2240.pieces⟩,Rebate800OrdinaryScanReads2238To2240.Stage2240.quadraticRuns⟩,Rebate800OrdinaryScanReads2238To2240.Stage2240.fullRuns⟩

private theorem middle2239 :
    (archivedHeadStep 2238 Rebate800OrdinaryScanReads2236To2238.packed recipe2239).any (observeHead 2239)=true :=
  lateStockEq% "Archived affine projection 2239"

private theorem block2238 : OldProjectedBlock 2238 2240 Rebate800OrdinaryScanReads2236To2238.packed Rebate800OrdinaryScanReads2238To2240.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2238To2240.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2238To2240.reads 2238 Rebate800OrdinaryScanReads2236To2238.packed
      [recipe2239,recipe2240]=some Rebate800OrdinaryScanReads2238To2240.packed from Rebate800OrdinaryScanReads2238To2240.checked)
    middle2239 final2240
private theorem final2242 : observeHead 2242 Rebate800OrdinaryScanReads2240To2242.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2242"

private def recipe2241 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2240To2242.Stage2241.overrides,Rebate800OrdinaryScanReads2240To2242.Stage2241.pieces⟩,Rebate800OrdinaryScanReads2240To2242.Stage2241.quadraticRuns⟩,Rebate800OrdinaryScanReads2240To2242.Stage2241.fullRuns⟩

private def recipe2242 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2240To2242.Stage2242.overrides,Rebate800OrdinaryScanReads2240To2242.Stage2242.pieces⟩,Rebate800OrdinaryScanReads2240To2242.Stage2242.quadraticRuns⟩,Rebate800OrdinaryScanReads2240To2242.Stage2242.fullRuns⟩

private theorem middle2241 :
    (archivedHeadStep 2240 Rebate800OrdinaryScanReads2238To2240.packed recipe2241).any (observeHead 2241)=true :=
  lateStockEq% "Archived affine projection 2241"

private theorem block2240 : OldProjectedBlock 2240 2242 Rebate800OrdinaryScanReads2238To2240.packed Rebate800OrdinaryScanReads2240To2242.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2240To2242.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2240To2242.reads 2240 Rebate800OrdinaryScanReads2238To2240.packed
      [recipe2241,recipe2242]=some Rebate800OrdinaryScanReads2240To2242.packed from Rebate800OrdinaryScanReads2240To2242.checked)
    middle2241 final2242
private theorem final2244 : observeHead 2244 Rebate800OrdinaryScanReads2242To2244.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2244"

private def recipe2243 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2242To2244.Stage2243.overrides,Rebate800OrdinaryScanReads2242To2244.Stage2243.pieces⟩,Rebate800OrdinaryScanReads2242To2244.Stage2243.quadraticRuns⟩,Rebate800OrdinaryScanReads2242To2244.Stage2243.fullRuns⟩

private def recipe2244 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2242To2244.Stage2244.overrides,Rebate800OrdinaryScanReads2242To2244.Stage2244.pieces⟩,Rebate800OrdinaryScanReads2242To2244.Stage2244.quadraticRuns⟩,Rebate800OrdinaryScanReads2242To2244.Stage2244.fullRuns⟩

private theorem middle2243 :
    (archivedHeadStep 2242 Rebate800OrdinaryScanReads2240To2242.packed recipe2243).any (observeHead 2243)=true :=
  lateStockEq% "Archived affine projection 2243"

private theorem block2242 : OldProjectedBlock 2242 2244 Rebate800OrdinaryScanReads2240To2242.packed Rebate800OrdinaryScanReads2242To2244.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2242To2244.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2242To2244.reads 2242 Rebate800OrdinaryScanReads2240To2242.packed
      [recipe2243,recipe2244]=some Rebate800OrdinaryScanReads2242To2244.packed from Rebate800OrdinaryScanReads2242To2244.checked)
    middle2243 final2244
private theorem final2246 : observeHead 2246 Rebate800OrdinaryScanReads2244To2246.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2246"

private def recipe2245 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2244To2246.Stage2245.overrides,Rebate800OrdinaryScanReads2244To2246.Stage2245.pieces⟩,Rebate800OrdinaryScanReads2244To2246.Stage2245.quadraticRuns⟩,Rebate800OrdinaryScanReads2244To2246.Stage2245.fullRuns⟩

private def recipe2246 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2244To2246.Stage2246.overrides,Rebate800OrdinaryScanReads2244To2246.Stage2246.pieces⟩,Rebate800OrdinaryScanReads2244To2246.Stage2246.quadraticRuns⟩,Rebate800OrdinaryScanReads2244To2246.Stage2246.fullRuns⟩

private theorem middle2245 :
    (archivedHeadStep 2244 Rebate800OrdinaryScanReads2242To2244.packed recipe2245).any (observeHead 2245)=true :=
  lateStockEq% "Archived affine projection 2245"

private theorem block2244 : OldProjectedBlock 2244 2246 Rebate800OrdinaryScanReads2242To2244.packed Rebate800OrdinaryScanReads2244To2246.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2244To2246.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2244To2246.reads 2244 Rebate800OrdinaryScanReads2242To2244.packed
      [recipe2245,recipe2246]=some Rebate800OrdinaryScanReads2244To2246.packed from Rebate800OrdinaryScanReads2244To2246.checked)
    middle2245 final2246
private theorem final2248 : observeHead 2248 Rebate800OrdinaryScanReads2246To2248.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2248"

private def recipe2247 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2246To2248.Stage2247.overrides,Rebate800OrdinaryScanReads2246To2248.Stage2247.pieces⟩,Rebate800OrdinaryScanReads2246To2248.Stage2247.quadraticRuns⟩,Rebate800OrdinaryScanReads2246To2248.Stage2247.fullRuns⟩

private def recipe2248 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2246To2248.Stage2248.overrides,Rebate800OrdinaryScanReads2246To2248.Stage2248.pieces⟩,Rebate800OrdinaryScanReads2246To2248.Stage2248.quadraticRuns⟩,Rebate800OrdinaryScanReads2246To2248.Stage2248.fullRuns⟩

private theorem middle2247 :
    (archivedHeadStep 2246 Rebate800OrdinaryScanReads2244To2246.packed recipe2247).any (observeHead 2247)=true :=
  lateStockEq% "Archived affine projection 2247"

private theorem block2246 : OldProjectedBlock 2246 2248 Rebate800OrdinaryScanReads2244To2246.packed Rebate800OrdinaryScanReads2246To2248.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2246To2248.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2246To2248.reads 2246 Rebate800OrdinaryScanReads2244To2246.packed
      [recipe2247,recipe2248]=some Rebate800OrdinaryScanReads2246To2248.packed from Rebate800OrdinaryScanReads2246To2248.checked)
    middle2247 final2248
private theorem final2250 : observeHead 2250 Rebate800OrdinaryScanReads2248To2250.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2250"

private def recipe2249 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2248To2250.Stage2249.overrides,Rebate800OrdinaryScanReads2248To2250.Stage2249.pieces⟩,Rebate800OrdinaryScanReads2248To2250.Stage2249.quadraticRuns⟩,Rebate800OrdinaryScanReads2248To2250.Stage2249.fullRuns⟩

private def recipe2250 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2248To2250.Stage2250.overrides,Rebate800OrdinaryScanReads2248To2250.Stage2250.pieces⟩,Rebate800OrdinaryScanReads2248To2250.Stage2250.quadraticRuns⟩,Rebate800OrdinaryScanReads2248To2250.Stage2250.fullRuns⟩

private theorem middle2249 :
    (archivedHeadStep 2248 Rebate800OrdinaryScanReads2246To2248.packed recipe2249).any (observeHead 2249)=true :=
  lateStockEq% "Archived affine projection 2249"

private theorem block2248 : OldProjectedBlock 2248 2250 Rebate800OrdinaryScanReads2246To2248.packed Rebate800OrdinaryScanReads2248To2250.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2248To2250.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2248To2250.reads 2248 Rebate800OrdinaryScanReads2246To2248.packed
      [recipe2249,recipe2250]=some Rebate800OrdinaryScanReads2248To2250.packed from Rebate800OrdinaryScanReads2248To2250.checked)
    middle2249 final2250
private theorem final2252 : observeHead 2252 Rebate800OrdinaryScanReads2250To2252.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2252"

private def recipe2251 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2250To2252.Stage2251.overrides,Rebate800OrdinaryScanReads2250To2252.Stage2251.pieces⟩,Rebate800OrdinaryScanReads2250To2252.Stage2251.quadraticRuns⟩,Rebate800OrdinaryScanReads2250To2252.Stage2251.fullRuns⟩

private def recipe2252 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2250To2252.Stage2252.overrides,Rebate800OrdinaryScanReads2250To2252.Stage2252.pieces⟩,Rebate800OrdinaryScanReads2250To2252.Stage2252.quadraticRuns⟩,Rebate800OrdinaryScanReads2250To2252.Stage2252.fullRuns⟩

private theorem middle2251 :
    (archivedHeadStep 2250 Rebate800OrdinaryScanReads2248To2250.packed recipe2251).any (observeHead 2251)=true :=
  lateStockEq% "Archived affine projection 2251"

private theorem block2250 : OldProjectedBlock 2250 2252 Rebate800OrdinaryScanReads2248To2250.packed Rebate800OrdinaryScanReads2250To2252.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2250To2252.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2250To2252.reads 2250 Rebate800OrdinaryScanReads2248To2250.packed
      [recipe2251,recipe2252]=some Rebate800OrdinaryScanReads2250To2252.packed from Rebate800OrdinaryScanReads2250To2252.checked)
    middle2251 final2252
private theorem final2254 : observeHead 2254 Rebate800OrdinaryScanReads2252To2254.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2254"

private def recipe2253 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2252To2254.Stage2253.overrides,Rebate800OrdinaryScanReads2252To2254.Stage2253.pieces⟩,Rebate800OrdinaryScanReads2252To2254.Stage2253.quadraticRuns⟩,Rebate800OrdinaryScanReads2252To2254.Stage2253.fullRuns⟩

private def recipe2254 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2252To2254.Stage2254.overrides,Rebate800OrdinaryScanReads2252To2254.Stage2254.pieces⟩,Rebate800OrdinaryScanReads2252To2254.Stage2254.quadraticRuns⟩,Rebate800OrdinaryScanReads2252To2254.Stage2254.fullRuns⟩

private theorem middle2253 :
    (archivedHeadStep 2252 Rebate800OrdinaryScanReads2250To2252.packed recipe2253).any (observeHead 2253)=true :=
  lateStockEq% "Archived affine projection 2253"

private theorem block2252 : OldProjectedBlock 2252 2254 Rebate800OrdinaryScanReads2250To2252.packed Rebate800OrdinaryScanReads2252To2254.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2252To2254.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2252To2254.reads 2252 Rebate800OrdinaryScanReads2250To2252.packed
      [recipe2253,recipe2254]=some Rebate800OrdinaryScanReads2252To2254.packed from Rebate800OrdinaryScanReads2252To2254.checked)
    middle2253 final2254
private theorem final2256 : observeHead 2256 Rebate800OrdinaryScanReads2254To2256.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2256"

private def recipe2255 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2254To2256.Stage2255.overrides,Rebate800OrdinaryScanReads2254To2256.Stage2255.pieces⟩,Rebate800OrdinaryScanReads2254To2256.Stage2255.quadraticRuns⟩,Rebate800OrdinaryScanReads2254To2256.Stage2255.fullRuns⟩

private def recipe2256 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2254To2256.Stage2256.overrides,Rebate800OrdinaryScanReads2254To2256.Stage2256.pieces⟩,Rebate800OrdinaryScanReads2254To2256.Stage2256.quadraticRuns⟩,Rebate800OrdinaryScanReads2254To2256.Stage2256.fullRuns⟩

private theorem middle2255 :
    (archivedHeadStep 2254 Rebate800OrdinaryScanReads2252To2254.packed recipe2255).any (observeHead 2255)=true :=
  lateStockEq% "Archived affine projection 2255"

private theorem block2254 : OldProjectedBlock 2254 2256 Rebate800OrdinaryScanReads2252To2254.packed Rebate800OrdinaryScanReads2254To2256.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2254To2256.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2254To2256.reads 2254 Rebate800OrdinaryScanReads2252To2254.packed
      [recipe2255,recipe2256]=some Rebate800OrdinaryScanReads2254To2256.packed from Rebate800OrdinaryScanReads2254To2256.checked)
    middle2255 final2256
private theorem final2258 : observeHead 2258 Rebate800OrdinaryScanReads2256To2258.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2258"

private def recipe2257 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2256To2258.Stage2257.overrides,Rebate800OrdinaryScanReads2256To2258.Stage2257.pieces⟩,Rebate800OrdinaryScanReads2256To2258.Stage2257.quadraticRuns⟩,Rebate800OrdinaryScanReads2256To2258.Stage2257.fullRuns⟩

private def recipe2258 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2256To2258.Stage2258.overrides,Rebate800OrdinaryScanReads2256To2258.Stage2258.pieces⟩,Rebate800OrdinaryScanReads2256To2258.Stage2258.quadraticRuns⟩,Rebate800OrdinaryScanReads2256To2258.Stage2258.fullRuns⟩

private theorem middle2257 :
    (archivedHeadStep 2256 Rebate800OrdinaryScanReads2254To2256.packed recipe2257).any (observeHead 2257)=true :=
  lateStockEq% "Archived affine projection 2257"

private theorem block2256 : OldProjectedBlock 2256 2258 Rebate800OrdinaryScanReads2254To2256.packed Rebate800OrdinaryScanReads2256To2258.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2256To2258.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2256To2258.reads 2256 Rebate800OrdinaryScanReads2254To2256.packed
      [recipe2257,recipe2258]=some Rebate800OrdinaryScanReads2256To2258.packed from Rebate800OrdinaryScanReads2256To2258.checked)
    middle2257 final2258
private theorem final2260 : observeHead 2260 Rebate800OrdinaryScanReads2258To2260.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2260"

private def recipe2259 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2258To2260.Stage2259.overrides,Rebate800OrdinaryScanReads2258To2260.Stage2259.pieces⟩,Rebate800OrdinaryScanReads2258To2260.Stage2259.quadraticRuns⟩,Rebate800OrdinaryScanReads2258To2260.Stage2259.fullRuns⟩

private def recipe2260 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2258To2260.Stage2260.overrides,Rebate800OrdinaryScanReads2258To2260.Stage2260.pieces⟩,Rebate800OrdinaryScanReads2258To2260.Stage2260.quadraticRuns⟩,Rebate800OrdinaryScanReads2258To2260.Stage2260.fullRuns⟩

private theorem middle2259 :
    (archivedHeadStep 2258 Rebate800OrdinaryScanReads2256To2258.packed recipe2259).any (observeHead 2259)=true :=
  lateStockEq% "Archived affine projection 2259"

private theorem block2258 : OldProjectedBlock 2258 2260 Rebate800OrdinaryScanReads2256To2258.packed Rebate800OrdinaryScanReads2258To2260.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2258To2260.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2258To2260.reads 2258 Rebate800OrdinaryScanReads2256To2258.packed
      [recipe2259,recipe2260]=some Rebate800OrdinaryScanReads2258To2260.packed from Rebate800OrdinaryScanReads2258To2260.checked)
    middle2259 final2260
private theorem final2262 : observeHead 2262 Rebate800OrdinaryScanReads2260To2262.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2262"

private def recipe2261 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2260To2262.Stage2261.overrides,Rebate800OrdinaryScanReads2260To2262.Stage2261.pieces⟩,Rebate800OrdinaryScanReads2260To2262.Stage2261.quadraticRuns⟩,Rebate800OrdinaryScanReads2260To2262.Stage2261.fullRuns⟩

private def recipe2262 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2260To2262.Stage2262.overrides,Rebate800OrdinaryScanReads2260To2262.Stage2262.pieces⟩,Rebate800OrdinaryScanReads2260To2262.Stage2262.quadraticRuns⟩,Rebate800OrdinaryScanReads2260To2262.Stage2262.fullRuns⟩

private theorem middle2261 :
    (archivedHeadStep 2260 Rebate800OrdinaryScanReads2258To2260.packed recipe2261).any (observeHead 2261)=true :=
  lateStockEq% "Archived affine projection 2261"

private theorem block2260 : OldProjectedBlock 2260 2262 Rebate800OrdinaryScanReads2258To2260.packed Rebate800OrdinaryScanReads2260To2262.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2260To2262.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2260To2262.reads 2260 Rebate800OrdinaryScanReads2258To2260.packed
      [recipe2261,recipe2262]=some Rebate800OrdinaryScanReads2260To2262.packed from Rebate800OrdinaryScanReads2260To2262.checked)
    middle2261 final2262
private theorem final2264 : observeHead 2264 Rebate800OrdinaryScanReads2262To2264.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2264"

private def recipe2263 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2262To2264.Stage2263.overrides,Rebate800OrdinaryScanReads2262To2264.Stage2263.pieces⟩,Rebate800OrdinaryScanReads2262To2264.Stage2263.quadraticRuns⟩,Rebate800OrdinaryScanReads2262To2264.Stage2263.fullRuns⟩

private def recipe2264 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2262To2264.Stage2264.overrides,Rebate800OrdinaryScanReads2262To2264.Stage2264.pieces⟩,Rebate800OrdinaryScanReads2262To2264.Stage2264.quadraticRuns⟩,Rebate800OrdinaryScanReads2262To2264.Stage2264.fullRuns⟩

private theorem middle2263 :
    (archivedHeadStep 2262 Rebate800OrdinaryScanReads2260To2262.packed recipe2263).any (observeHead 2263)=true :=
  lateStockEq% "Archived affine projection 2263"

private theorem block2262 : OldProjectedBlock 2262 2264 Rebate800OrdinaryScanReads2260To2262.packed Rebate800OrdinaryScanReads2262To2264.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2262To2264.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2262To2264.reads 2262 Rebate800OrdinaryScanReads2260To2262.packed
      [recipe2263,recipe2264]=some Rebate800OrdinaryScanReads2262To2264.packed from Rebate800OrdinaryScanReads2262To2264.checked)
    middle2263 final2264
private theorem final2266 : observeHead 2266 Rebate800OrdinaryScanReads2264To2266.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2266"

private def recipe2265 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2264To2266.Stage2265.overrides,Rebate800OrdinaryScanReads2264To2266.Stage2265.pieces⟩,Rebate800OrdinaryScanReads2264To2266.Stage2265.quadraticRuns⟩,Rebate800OrdinaryScanReads2264To2266.Stage2265.fullRuns⟩

private def recipe2266 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2264To2266.Stage2266.overrides,Rebate800OrdinaryScanReads2264To2266.Stage2266.pieces⟩,Rebate800OrdinaryScanReads2264To2266.Stage2266.quadraticRuns⟩,Rebate800OrdinaryScanReads2264To2266.Stage2266.fullRuns⟩

private theorem middle2265 :
    (archivedHeadStep 2264 Rebate800OrdinaryScanReads2262To2264.packed recipe2265).any (observeHead 2265)=true :=
  lateStockEq% "Archived affine projection 2265"

private theorem block2264 : OldProjectedBlock 2264 2266 Rebate800OrdinaryScanReads2262To2264.packed Rebate800OrdinaryScanReads2264To2266.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2264To2266.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2264To2266.reads 2264 Rebate800OrdinaryScanReads2262To2264.packed
      [recipe2265,recipe2266]=some Rebate800OrdinaryScanReads2264To2266.packed from Rebate800OrdinaryScanReads2264To2266.checked)
    middle2265 final2266
private theorem final2268 : observeHead 2268 Rebate800OrdinaryScanReads2266To2268.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2268"

private def recipe2267 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2266To2268.Stage2267.overrides,Rebate800OrdinaryScanReads2266To2268.Stage2267.pieces⟩,Rebate800OrdinaryScanReads2266To2268.Stage2267.quadraticRuns⟩,Rebate800OrdinaryScanReads2266To2268.Stage2267.fullRuns⟩

private def recipe2268 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2266To2268.Stage2268.overrides,Rebate800OrdinaryScanReads2266To2268.Stage2268.pieces⟩,Rebate800OrdinaryScanReads2266To2268.Stage2268.quadraticRuns⟩,Rebate800OrdinaryScanReads2266To2268.Stage2268.fullRuns⟩

private theorem middle2267 :
    (archivedHeadStep 2266 Rebate800OrdinaryScanReads2264To2266.packed recipe2267).any (observeHead 2267)=true :=
  lateStockEq% "Archived affine projection 2267"

private theorem block2266 : OldProjectedBlock 2266 2268 Rebate800OrdinaryScanReads2264To2266.packed Rebate800OrdinaryScanReads2266To2268.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2266To2268.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2266To2268.reads 2266 Rebate800OrdinaryScanReads2264To2266.packed
      [recipe2267,recipe2268]=some Rebate800OrdinaryScanReads2266To2268.packed from Rebate800OrdinaryScanReads2266To2268.checked)
    middle2267 final2268
private theorem final2270 : observeHead 2270 Rebate800OrdinaryScanReads2268To2270.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2270"

private def recipe2269 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2268To2270.Stage2269.overrides,Rebate800OrdinaryScanReads2268To2270.Stage2269.pieces⟩,Rebate800OrdinaryScanReads2268To2270.Stage2269.quadraticRuns⟩,Rebate800OrdinaryScanReads2268To2270.Stage2269.fullRuns⟩

private def recipe2270 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2268To2270.Stage2270.overrides,Rebate800OrdinaryScanReads2268To2270.Stage2270.pieces⟩,Rebate800OrdinaryScanReads2268To2270.Stage2270.quadraticRuns⟩,Rebate800OrdinaryScanReads2268To2270.Stage2270.fullRuns⟩

private theorem middle2269 :
    (archivedHeadStep 2268 Rebate800OrdinaryScanReads2266To2268.packed recipe2269).any (observeHead 2269)=true :=
  lateStockEq% "Archived affine projection 2269"

private theorem block2268 : OldProjectedBlock 2268 2270 Rebate800OrdinaryScanReads2266To2268.packed Rebate800OrdinaryScanReads2268To2270.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2268To2270.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2268To2270.reads 2268 Rebate800OrdinaryScanReads2266To2268.packed
      [recipe2269,recipe2270]=some Rebate800OrdinaryScanReads2268To2270.packed from Rebate800OrdinaryScanReads2268To2270.checked)
    middle2269 final2270
private theorem final2272 : observeHead 2272 Rebate800OrdinaryScanReads2270To2272.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2272"

private def recipe2271 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2270To2272.Stage2271.overrides,Rebate800OrdinaryScanReads2270To2272.Stage2271.pieces⟩,Rebate800OrdinaryScanReads2270To2272.Stage2271.quadraticRuns⟩,Rebate800OrdinaryScanReads2270To2272.Stage2271.fullRuns⟩

private def recipe2272 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2270To2272.Stage2272.overrides,Rebate800OrdinaryScanReads2270To2272.Stage2272.pieces⟩,Rebate800OrdinaryScanReads2270To2272.Stage2272.quadraticRuns⟩,Rebate800OrdinaryScanReads2270To2272.Stage2272.fullRuns⟩

private theorem middle2271 :
    (archivedHeadStep 2270 Rebate800OrdinaryScanReads2268To2270.packed recipe2271).any (observeHead 2271)=true :=
  lateStockEq% "Archived affine projection 2271"

private theorem block2270 : OldProjectedBlock 2270 2272 Rebate800OrdinaryScanReads2268To2270.packed Rebate800OrdinaryScanReads2270To2272.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2270To2272.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2270To2272.reads 2270 Rebate800OrdinaryScanReads2268To2270.packed
      [recipe2271,recipe2272]=some Rebate800OrdinaryScanReads2270To2272.packed from Rebate800OrdinaryScanReads2270To2272.checked)
    middle2271 final2272
private theorem final2274 : observeHead 2274 Rebate800OrdinaryScanReads2272To2274.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2274"

private def recipe2273 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2272To2274.Stage2273.overrides,Rebate800OrdinaryScanReads2272To2274.Stage2273.pieces⟩,Rebate800OrdinaryScanReads2272To2274.Stage2273.quadraticRuns⟩,Rebate800OrdinaryScanReads2272To2274.Stage2273.fullRuns⟩

private def recipe2274 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2272To2274.Stage2274.overrides,Rebate800OrdinaryScanReads2272To2274.Stage2274.pieces⟩,Rebate800OrdinaryScanReads2272To2274.Stage2274.quadraticRuns⟩,Rebate800OrdinaryScanReads2272To2274.Stage2274.fullRuns⟩

private theorem middle2273 :
    (archivedHeadStep 2272 Rebate800OrdinaryScanReads2270To2272.packed recipe2273).any (observeHead 2273)=true :=
  lateStockEq% "Archived affine projection 2273"

private theorem block2272 : OldProjectedBlock 2272 2274 Rebate800OrdinaryScanReads2270To2272.packed Rebate800OrdinaryScanReads2272To2274.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2272To2274.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2272To2274.reads 2272 Rebate800OrdinaryScanReads2270To2272.packed
      [recipe2273,recipe2274]=some Rebate800OrdinaryScanReads2272To2274.packed from Rebate800OrdinaryScanReads2272To2274.checked)
    middle2273 final2274
private theorem final2276 : observeHead 2276 Rebate800OrdinaryScanReads2274To2276.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2276"

private def recipe2275 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2274To2276.Stage2275.overrides,Rebate800OrdinaryScanReads2274To2276.Stage2275.pieces⟩,Rebate800OrdinaryScanReads2274To2276.Stage2275.quadraticRuns⟩,Rebate800OrdinaryScanReads2274To2276.Stage2275.fullRuns⟩

private def recipe2276 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2274To2276.Stage2276.overrides,Rebate800OrdinaryScanReads2274To2276.Stage2276.pieces⟩,Rebate800OrdinaryScanReads2274To2276.Stage2276.quadraticRuns⟩,Rebate800OrdinaryScanReads2274To2276.Stage2276.fullRuns⟩

private theorem middle2275 :
    (archivedHeadStep 2274 Rebate800OrdinaryScanReads2272To2274.packed recipe2275).any (observeHead 2275)=true :=
  lateStockEq% "Archived affine projection 2275"

private theorem block2274 : OldProjectedBlock 2274 2276 Rebate800OrdinaryScanReads2272To2274.packed Rebate800OrdinaryScanReads2274To2276.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2274To2276.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2274To2276.reads 2274 Rebate800OrdinaryScanReads2272To2274.packed
      [recipe2275,recipe2276]=some Rebate800OrdinaryScanReads2274To2276.packed from Rebate800OrdinaryScanReads2274To2276.checked)
    middle2275 final2276
private theorem final2278 : observeHead 2278 Rebate800OrdinaryScanReads2276To2278.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2278"

private def recipe2277 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2276To2278.Stage2277.overrides,Rebate800OrdinaryScanReads2276To2278.Stage2277.pieces⟩,Rebate800OrdinaryScanReads2276To2278.Stage2277.quadraticRuns⟩,Rebate800OrdinaryScanReads2276To2278.Stage2277.fullRuns⟩

private def recipe2278 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2276To2278.Stage2278.overrides,Rebate800OrdinaryScanReads2276To2278.Stage2278.pieces⟩,Rebate800OrdinaryScanReads2276To2278.Stage2278.quadraticRuns⟩,Rebate800OrdinaryScanReads2276To2278.Stage2278.fullRuns⟩

private theorem middle2277 :
    (archivedHeadStep 2276 Rebate800OrdinaryScanReads2274To2276.packed recipe2277).any (observeHead 2277)=true :=
  lateStockEq% "Archived affine projection 2277"

private theorem block2276 : OldProjectedBlock 2276 2278 Rebate800OrdinaryScanReads2274To2276.packed Rebate800OrdinaryScanReads2276To2278.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2276To2278.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2276To2278.reads 2276 Rebate800OrdinaryScanReads2274To2276.packed
      [recipe2277,recipe2278]=some Rebate800OrdinaryScanReads2276To2278.packed from Rebate800OrdinaryScanReads2276To2278.checked)
    middle2277 final2278
private theorem final2280 : observeHead 2280 Rebate800OrdinaryScanReads2278To2280.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2280"

private def recipe2279 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2278To2280.Stage2279.overrides,Rebate800OrdinaryScanReads2278To2280.Stage2279.pieces⟩,Rebate800OrdinaryScanReads2278To2280.Stage2279.quadraticRuns⟩,Rebate800OrdinaryScanReads2278To2280.Stage2279.fullRuns⟩

private def recipe2280 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2278To2280.Stage2280.overrides,Rebate800OrdinaryScanReads2278To2280.Stage2280.pieces⟩,Rebate800OrdinaryScanReads2278To2280.Stage2280.quadraticRuns⟩,Rebate800OrdinaryScanReads2278To2280.Stage2280.fullRuns⟩

private theorem middle2279 :
    (archivedHeadStep 2278 Rebate800OrdinaryScanReads2276To2278.packed recipe2279).any (observeHead 2279)=true :=
  lateStockEq% "Archived affine projection 2279"

private theorem block2278 : OldProjectedBlock 2278 2280 Rebate800OrdinaryScanReads2276To2278.packed Rebate800OrdinaryScanReads2278To2280.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2278To2280.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2278To2280.reads 2278 Rebate800OrdinaryScanReads2276To2278.packed
      [recipe2279,recipe2280]=some Rebate800OrdinaryScanReads2278To2280.packed from Rebate800OrdinaryScanReads2278To2280.checked)
    middle2279 final2280
private theorem final2282 : observeHead 2282 Rebate800OrdinaryScanReads2280To2282.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2282"

private def recipe2281 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2280To2282.Stage2281.overrides,Rebate800OrdinaryScanReads2280To2282.Stage2281.pieces⟩,Rebate800OrdinaryScanReads2280To2282.Stage2281.quadraticRuns⟩,Rebate800OrdinaryScanReads2280To2282.Stage2281.fullRuns⟩

private def recipe2282 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2280To2282.Stage2282.overrides,Rebate800OrdinaryScanReads2280To2282.Stage2282.pieces⟩,Rebate800OrdinaryScanReads2280To2282.Stage2282.quadraticRuns⟩,Rebate800OrdinaryScanReads2280To2282.Stage2282.fullRuns⟩

private theorem middle2281 :
    (archivedHeadStep 2280 Rebate800OrdinaryScanReads2278To2280.packed recipe2281).any (observeHead 2281)=true :=
  lateStockEq% "Archived affine projection 2281"

private theorem block2280 : OldProjectedBlock 2280 2282 Rebate800OrdinaryScanReads2278To2280.packed Rebate800OrdinaryScanReads2280To2282.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2280To2282.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2280To2282.reads 2280 Rebate800OrdinaryScanReads2278To2280.packed
      [recipe2281,recipe2282]=some Rebate800OrdinaryScanReads2280To2282.packed from Rebate800OrdinaryScanReads2280To2282.checked)
    middle2281 final2282
private theorem final2284 : observeHead 2284 Rebate800OrdinaryScanReads2282To2284.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2284"

private def recipe2283 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2282To2284.Stage2283.overrides,Rebate800OrdinaryScanReads2282To2284.Stage2283.pieces⟩,Rebate800OrdinaryScanReads2282To2284.Stage2283.quadraticRuns⟩,Rebate800OrdinaryScanReads2282To2284.Stage2283.fullRuns⟩

private def recipe2284 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2282To2284.Stage2284.overrides,Rebate800OrdinaryScanReads2282To2284.Stage2284.pieces⟩,Rebate800OrdinaryScanReads2282To2284.Stage2284.quadraticRuns⟩,Rebate800OrdinaryScanReads2282To2284.Stage2284.fullRuns⟩

private theorem middle2283 :
    (archivedHeadStep 2282 Rebate800OrdinaryScanReads2280To2282.packed recipe2283).any (observeHead 2283)=true :=
  lateStockEq% "Archived affine projection 2283"

private theorem block2282 : OldProjectedBlock 2282 2284 Rebate800OrdinaryScanReads2280To2282.packed Rebate800OrdinaryScanReads2282To2284.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2282To2284.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2282To2284.reads 2282 Rebate800OrdinaryScanReads2280To2282.packed
      [recipe2283,recipe2284]=some Rebate800OrdinaryScanReads2282To2284.packed from Rebate800OrdinaryScanReads2282To2284.checked)
    middle2283 final2284
private theorem final2286 : observeHead 2286 Rebate800OrdinaryScanReads2284To2286.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2286"

private def recipe2285 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2284To2286.Stage2285.overrides,Rebate800OrdinaryScanReads2284To2286.Stage2285.pieces⟩,Rebate800OrdinaryScanReads2284To2286.Stage2285.quadraticRuns⟩,Rebate800OrdinaryScanReads2284To2286.Stage2285.fullRuns⟩

private def recipe2286 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2284To2286.Stage2286.overrides,Rebate800OrdinaryScanReads2284To2286.Stage2286.pieces⟩,Rebate800OrdinaryScanReads2284To2286.Stage2286.quadraticRuns⟩,Rebate800OrdinaryScanReads2284To2286.Stage2286.fullRuns⟩

private theorem middle2285 :
    (archivedHeadStep 2284 Rebate800OrdinaryScanReads2282To2284.packed recipe2285).any (observeHead 2285)=true :=
  lateStockEq% "Archived affine projection 2285"

private theorem block2284 : OldProjectedBlock 2284 2286 Rebate800OrdinaryScanReads2282To2284.packed Rebate800OrdinaryScanReads2284To2286.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2284To2286.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2284To2286.reads 2284 Rebate800OrdinaryScanReads2282To2284.packed
      [recipe2285,recipe2286]=some Rebate800OrdinaryScanReads2284To2286.packed from Rebate800OrdinaryScanReads2284To2286.checked)
    middle2285 final2286
private theorem final2288 : observeHead 2288 Rebate800OrdinaryScanReads2286To2288.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2288"

private def recipe2287 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2286To2288.Stage2287.overrides,Rebate800OrdinaryScanReads2286To2288.Stage2287.pieces⟩,Rebate800OrdinaryScanReads2286To2288.Stage2287.quadraticRuns⟩,Rebate800OrdinaryScanReads2286To2288.Stage2287.fullRuns⟩

private def recipe2288 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2286To2288.Stage2288.overrides,Rebate800OrdinaryScanReads2286To2288.Stage2288.pieces⟩,Rebate800OrdinaryScanReads2286To2288.Stage2288.quadraticRuns⟩,Rebate800OrdinaryScanReads2286To2288.Stage2288.fullRuns⟩

private theorem middle2287 :
    (archivedHeadStep 2286 Rebate800OrdinaryScanReads2284To2286.packed recipe2287).any (observeHead 2287)=true :=
  lateStockEq% "Archived affine projection 2287"

private theorem block2286 : OldProjectedBlock 2286 2288 Rebate800OrdinaryScanReads2284To2286.packed Rebate800OrdinaryScanReads2286To2288.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2286To2288.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2286To2288.reads 2286 Rebate800OrdinaryScanReads2284To2286.packed
      [recipe2287,recipe2288]=some Rebate800OrdinaryScanReads2286To2288.packed from Rebate800OrdinaryScanReads2286To2288.checked)
    middle2287 final2288
private theorem final2290 : observeHead 2290 Rebate800OrdinaryScanReads2288To2290.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2290"

private def recipe2289 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2288To2290.Stage2289.overrides,Rebate800OrdinaryScanReads2288To2290.Stage2289.pieces⟩,Rebate800OrdinaryScanReads2288To2290.Stage2289.quadraticRuns⟩,Rebate800OrdinaryScanReads2288To2290.Stage2289.fullRuns⟩

private def recipe2290 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2288To2290.Stage2290.overrides,Rebate800OrdinaryScanReads2288To2290.Stage2290.pieces⟩,Rebate800OrdinaryScanReads2288To2290.Stage2290.quadraticRuns⟩,Rebate800OrdinaryScanReads2288To2290.Stage2290.fullRuns⟩

private theorem middle2289 :
    (archivedHeadStep 2288 Rebate800OrdinaryScanReads2286To2288.packed recipe2289).any (observeHead 2289)=true :=
  lateStockEq% "Archived affine projection 2289"

private theorem block2288 : OldProjectedBlock 2288 2290 Rebate800OrdinaryScanReads2286To2288.packed Rebate800OrdinaryScanReads2288To2290.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2288To2290.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2288To2290.reads 2288 Rebate800OrdinaryScanReads2286To2288.packed
      [recipe2289,recipe2290]=some Rebate800OrdinaryScanReads2288To2290.packed from Rebate800OrdinaryScanReads2288To2290.checked)
    middle2289 final2290
private theorem final2292 : observeHead 2292 Rebate800OrdinaryScanReads2290To2292.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2292"

private def recipe2291 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2290To2292.Stage2291.overrides,Rebate800OrdinaryScanReads2290To2292.Stage2291.pieces⟩,Rebate800OrdinaryScanReads2290To2292.Stage2291.quadraticRuns⟩,Rebate800OrdinaryScanReads2290To2292.Stage2291.fullRuns⟩

private def recipe2292 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2290To2292.Stage2292.overrides,Rebate800OrdinaryScanReads2290To2292.Stage2292.pieces⟩,Rebate800OrdinaryScanReads2290To2292.Stage2292.quadraticRuns⟩,Rebate800OrdinaryScanReads2290To2292.Stage2292.fullRuns⟩

private theorem middle2291 :
    (archivedHeadStep 2290 Rebate800OrdinaryScanReads2288To2290.packed recipe2291).any (observeHead 2291)=true :=
  lateStockEq% "Archived affine projection 2291"

private theorem block2290 : OldProjectedBlock 2290 2292 Rebate800OrdinaryScanReads2288To2290.packed Rebate800OrdinaryScanReads2290To2292.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2290To2292.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2290To2292.reads 2290 Rebate800OrdinaryScanReads2288To2290.packed
      [recipe2291,recipe2292]=some Rebate800OrdinaryScanReads2290To2292.packed from Rebate800OrdinaryScanReads2290To2292.checked)
    middle2291 final2292
private theorem final2294 : observeHead 2294 Rebate800OrdinaryScanReads2292To2294.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2294"

private def recipe2293 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2292To2294.Stage2293.overrides,Rebate800OrdinaryScanReads2292To2294.Stage2293.pieces⟩,Rebate800OrdinaryScanReads2292To2294.Stage2293.quadraticRuns⟩,Rebate800OrdinaryScanReads2292To2294.Stage2293.fullRuns⟩

private def recipe2294 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2292To2294.Stage2294.overrides,Rebate800OrdinaryScanReads2292To2294.Stage2294.pieces⟩,Rebate800OrdinaryScanReads2292To2294.Stage2294.quadraticRuns⟩,Rebate800OrdinaryScanReads2292To2294.Stage2294.fullRuns⟩

private theorem middle2293 :
    (archivedHeadStep 2292 Rebate800OrdinaryScanReads2290To2292.packed recipe2293).any (observeHead 2293)=true :=
  lateStockEq% "Archived affine projection 2293"

private theorem block2292 : OldProjectedBlock 2292 2294 Rebate800OrdinaryScanReads2290To2292.packed Rebate800OrdinaryScanReads2292To2294.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2292To2294.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2292To2294.reads 2292 Rebate800OrdinaryScanReads2290To2292.packed
      [recipe2293,recipe2294]=some Rebate800OrdinaryScanReads2292To2294.packed from Rebate800OrdinaryScanReads2292To2294.checked)
    middle2293 final2294
private theorem final2296 : observeHead 2296 Rebate800OrdinaryScanReads2294To2296.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2296"

private def recipe2295 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2294To2296.Stage2295.overrides,Rebate800OrdinaryScanReads2294To2296.Stage2295.pieces⟩,Rebate800OrdinaryScanReads2294To2296.Stage2295.quadraticRuns⟩,Rebate800OrdinaryScanReads2294To2296.Stage2295.fullRuns⟩

private def recipe2296 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2294To2296.Stage2296.overrides,Rebate800OrdinaryScanReads2294To2296.Stage2296.pieces⟩,Rebate800OrdinaryScanReads2294To2296.Stage2296.quadraticRuns⟩,Rebate800OrdinaryScanReads2294To2296.Stage2296.fullRuns⟩

private theorem middle2295 :
    (archivedHeadStep 2294 Rebate800OrdinaryScanReads2292To2294.packed recipe2295).any (observeHead 2295)=true :=
  lateStockEq% "Archived affine projection 2295"

private theorem block2294 : OldProjectedBlock 2294 2296 Rebate800OrdinaryScanReads2292To2294.packed Rebate800OrdinaryScanReads2294To2296.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2294To2296.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2294To2296.reads 2294 Rebate800OrdinaryScanReads2292To2294.packed
      [recipe2295,recipe2296]=some Rebate800OrdinaryScanReads2294To2296.packed from Rebate800OrdinaryScanReads2294To2296.checked)
    middle2295 final2296
private theorem final2298 : observeHead 2298 Rebate800OrdinaryScanReads2296To2298.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2298"

private def recipe2297 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2296To2298.Stage2297.overrides,Rebate800OrdinaryScanReads2296To2298.Stage2297.pieces⟩,Rebate800OrdinaryScanReads2296To2298.Stage2297.quadraticRuns⟩,Rebate800OrdinaryScanReads2296To2298.Stage2297.fullRuns⟩

private def recipe2298 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2296To2298.Stage2298.overrides,Rebate800OrdinaryScanReads2296To2298.Stage2298.pieces⟩,Rebate800OrdinaryScanReads2296To2298.Stage2298.quadraticRuns⟩,Rebate800OrdinaryScanReads2296To2298.Stage2298.fullRuns⟩

private theorem middle2297 :
    (archivedHeadStep 2296 Rebate800OrdinaryScanReads2294To2296.packed recipe2297).any (observeHead 2297)=true :=
  lateStockEq% "Archived affine projection 2297"

private theorem block2296 : OldProjectedBlock 2296 2298 Rebate800OrdinaryScanReads2294To2296.packed Rebate800OrdinaryScanReads2296To2298.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2296To2298.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2296To2298.reads 2296 Rebate800OrdinaryScanReads2294To2296.packed
      [recipe2297,recipe2298]=some Rebate800OrdinaryScanReads2296To2298.packed from Rebate800OrdinaryScanReads2296To2298.checked)
    middle2297 final2298
private theorem final2300 : observeHead 2300 Rebate800OrdinaryScanReads2298To2300.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2300"

private def recipe2299 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2298To2300.Stage2299.overrides,Rebate800OrdinaryScanReads2298To2300.Stage2299.pieces⟩,Rebate800OrdinaryScanReads2298To2300.Stage2299.quadraticRuns⟩,Rebate800OrdinaryScanReads2298To2300.Stage2299.fullRuns⟩

private def recipe2300 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2298To2300.Stage2300.overrides,Rebate800OrdinaryScanReads2298To2300.Stage2300.pieces⟩,Rebate800OrdinaryScanReads2298To2300.Stage2300.quadraticRuns⟩,Rebate800OrdinaryScanReads2298To2300.Stage2300.fullRuns⟩

private theorem middle2299 :
    (archivedHeadStep 2298 Rebate800OrdinaryScanReads2296To2298.packed recipe2299).any (observeHead 2299)=true :=
  lateStockEq% "Archived affine projection 2299"

private theorem block2298 : OldProjectedBlock 2298 2300 Rebate800OrdinaryScanReads2296To2298.packed Rebate800OrdinaryScanReads2298To2300.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2298To2300.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2298To2300.reads 2298 Rebate800OrdinaryScanReads2296To2298.packed
      [recipe2299,recipe2300]=some Rebate800OrdinaryScanReads2298To2300.packed from Rebate800OrdinaryScanReads2298To2300.checked)
    middle2299 final2300
private theorem final2302 : observeHead 2302 Rebate800OrdinaryScanReads2300To2302.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2302"

private def recipe2301 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2300To2302.Stage2301.overrides,Rebate800OrdinaryScanReads2300To2302.Stage2301.pieces⟩,Rebate800OrdinaryScanReads2300To2302.Stage2301.quadraticRuns⟩,Rebate800OrdinaryScanReads2300To2302.Stage2301.fullRuns⟩

private def recipe2302 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2300To2302.Stage2302.overrides,Rebate800OrdinaryScanReads2300To2302.Stage2302.pieces⟩,Rebate800OrdinaryScanReads2300To2302.Stage2302.quadraticRuns⟩,Rebate800OrdinaryScanReads2300To2302.Stage2302.fullRuns⟩

private theorem middle2301 :
    (archivedHeadStep 2300 Rebate800OrdinaryScanReads2298To2300.packed recipe2301).any (observeHead 2301)=true :=
  lateStockEq% "Archived affine projection 2301"

private theorem block2300 : OldProjectedBlock 2300 2302 Rebate800OrdinaryScanReads2298To2300.packed Rebate800OrdinaryScanReads2300To2302.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2300To2302.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2300To2302.reads 2300 Rebate800OrdinaryScanReads2298To2300.packed
      [recipe2301,recipe2302]=some Rebate800OrdinaryScanReads2300To2302.packed from Rebate800OrdinaryScanReads2300To2302.checked)
    middle2301 final2302
private theorem final2304 : observeHead 2304 Rebate800OrdinaryScanReads2302To2304.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2304"

private def recipe2303 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2302To2304.Stage2303.overrides,Rebate800OrdinaryScanReads2302To2304.Stage2303.pieces⟩,Rebate800OrdinaryScanReads2302To2304.Stage2303.quadraticRuns⟩,Rebate800OrdinaryScanReads2302To2304.Stage2303.fullRuns⟩

private def recipe2304 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2302To2304.Stage2304.overrides,Rebate800OrdinaryScanReads2302To2304.Stage2304.pieces⟩,Rebate800OrdinaryScanReads2302To2304.Stage2304.quadraticRuns⟩,Rebate800OrdinaryScanReads2302To2304.Stage2304.fullRuns⟩

private theorem middle2303 :
    (archivedHeadStep 2302 Rebate800OrdinaryScanReads2300To2302.packed recipe2303).any (observeHead 2303)=true :=
  lateStockEq% "Archived affine projection 2303"

private theorem block2302 : OldProjectedBlock 2302 2304 Rebate800OrdinaryScanReads2300To2302.packed Rebate800OrdinaryScanReads2302To2304.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2302To2304.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2302To2304.reads 2302 Rebate800OrdinaryScanReads2300To2302.packed
      [recipe2303,recipe2304]=some Rebate800OrdinaryScanReads2302To2304.packed from Rebate800OrdinaryScanReads2302To2304.checked)
    middle2303 final2304
private theorem final2306 : observeHead 2306 Rebate800OrdinaryScanReads2304To2306.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2306"

private def recipe2305 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2304To2306.Stage2305.overrides,Rebate800OrdinaryScanReads2304To2306.Stage2305.pieces⟩,Rebate800OrdinaryScanReads2304To2306.Stage2305.quadraticRuns⟩,Rebate800OrdinaryScanReads2304To2306.Stage2305.fullRuns⟩

private def recipe2306 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2304To2306.Stage2306.overrides,Rebate800OrdinaryScanReads2304To2306.Stage2306.pieces⟩,Rebate800OrdinaryScanReads2304To2306.Stage2306.quadraticRuns⟩,Rebate800OrdinaryScanReads2304To2306.Stage2306.fullRuns⟩

private theorem middle2305 :
    (archivedHeadStep 2304 Rebate800OrdinaryScanReads2302To2304.packed recipe2305).any (observeHead 2305)=true :=
  lateStockEq% "Archived affine projection 2305"

private theorem block2304 : OldProjectedBlock 2304 2306 Rebate800OrdinaryScanReads2302To2304.packed Rebate800OrdinaryScanReads2304To2306.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2304To2306.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2304To2306.reads 2304 Rebate800OrdinaryScanReads2302To2304.packed
      [recipe2305,recipe2306]=some Rebate800OrdinaryScanReads2304To2306.packed from Rebate800OrdinaryScanReads2304To2306.checked)
    middle2305 final2306
private theorem final2308 : observeHead 2308 Rebate800OrdinaryScanReads2306To2308.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2308"

private def recipe2307 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2306To2308.Stage2307.overrides,Rebate800OrdinaryScanReads2306To2308.Stage2307.pieces⟩,Rebate800OrdinaryScanReads2306To2308.Stage2307.quadraticRuns⟩,Rebate800OrdinaryScanReads2306To2308.Stage2307.fullRuns⟩

private def recipe2308 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2306To2308.Stage2308.overrides,Rebate800OrdinaryScanReads2306To2308.Stage2308.pieces⟩,Rebate800OrdinaryScanReads2306To2308.Stage2308.quadraticRuns⟩,Rebate800OrdinaryScanReads2306To2308.Stage2308.fullRuns⟩

private theorem middle2307 :
    (archivedHeadStep 2306 Rebate800OrdinaryScanReads2304To2306.packed recipe2307).any (observeHead 2307)=true :=
  lateStockEq% "Archived affine projection 2307"

private theorem block2306 : OldProjectedBlock 2306 2308 Rebate800OrdinaryScanReads2304To2306.packed Rebate800OrdinaryScanReads2306To2308.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2306To2308.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2306To2308.reads 2306 Rebate800OrdinaryScanReads2304To2306.packed
      [recipe2307,recipe2308]=some Rebate800OrdinaryScanReads2306To2308.packed from Rebate800OrdinaryScanReads2306To2308.checked)
    middle2307 final2308
private theorem final2310 : observeHead 2310 Rebate800OrdinaryScanReads2308To2310.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2310"

private def recipe2309 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2308To2310.Stage2309.overrides,Rebate800OrdinaryScanReads2308To2310.Stage2309.pieces⟩,Rebate800OrdinaryScanReads2308To2310.Stage2309.quadraticRuns⟩,Rebate800OrdinaryScanReads2308To2310.Stage2309.fullRuns⟩

private def recipe2310 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2308To2310.Stage2310.overrides,Rebate800OrdinaryScanReads2308To2310.Stage2310.pieces⟩,Rebate800OrdinaryScanReads2308To2310.Stage2310.quadraticRuns⟩,Rebate800OrdinaryScanReads2308To2310.Stage2310.fullRuns⟩

private theorem middle2309 :
    (archivedHeadStep 2308 Rebate800OrdinaryScanReads2306To2308.packed recipe2309).any (observeHead 2309)=true :=
  lateStockEq% "Archived affine projection 2309"

private theorem block2308 : OldProjectedBlock 2308 2310 Rebate800OrdinaryScanReads2306To2308.packed Rebate800OrdinaryScanReads2308To2310.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2308To2310.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2308To2310.reads 2308 Rebate800OrdinaryScanReads2306To2308.packed
      [recipe2309,recipe2310]=some Rebate800OrdinaryScanReads2308To2310.packed from Rebate800OrdinaryScanReads2308To2310.checked)
    middle2309 final2310
private theorem final2312 : observeHead 2312 Rebate800OrdinaryScanReads2310To2312.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2312"

private def recipe2311 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2310To2312.Stage2311.overrides,Rebate800OrdinaryScanReads2310To2312.Stage2311.pieces⟩,Rebate800OrdinaryScanReads2310To2312.Stage2311.quadraticRuns⟩,Rebate800OrdinaryScanReads2310To2312.Stage2311.fullRuns⟩

private def recipe2312 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2310To2312.Stage2312.overrides,Rebate800OrdinaryScanReads2310To2312.Stage2312.pieces⟩,Rebate800OrdinaryScanReads2310To2312.Stage2312.quadraticRuns⟩,Rebate800OrdinaryScanReads2310To2312.Stage2312.fullRuns⟩

private theorem middle2311 :
    (archivedHeadStep 2310 Rebate800OrdinaryScanReads2308To2310.packed recipe2311).any (observeHead 2311)=true :=
  lateStockEq% "Archived affine projection 2311"

private theorem block2310 : OldProjectedBlock 2310 2312 Rebate800OrdinaryScanReads2308To2310.packed Rebate800OrdinaryScanReads2310To2312.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2310To2312.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2310To2312.reads 2310 Rebate800OrdinaryScanReads2308To2310.packed
      [recipe2311,recipe2312]=some Rebate800OrdinaryScanReads2310To2312.packed from Rebate800OrdinaryScanReads2310To2312.checked)
    middle2311 final2312
private theorem final2314 : observeHead 2314 Rebate800OrdinaryScanReads2312To2314.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2314"

private def recipe2313 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2312To2314.Stage2313.overrides,Rebate800OrdinaryScanReads2312To2314.Stage2313.pieces⟩,Rebate800OrdinaryScanReads2312To2314.Stage2313.quadraticRuns⟩,Rebate800OrdinaryScanReads2312To2314.Stage2313.fullRuns⟩

private def recipe2314 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2312To2314.Stage2314.overrides,Rebate800OrdinaryScanReads2312To2314.Stage2314.pieces⟩,Rebate800OrdinaryScanReads2312To2314.Stage2314.quadraticRuns⟩,Rebate800OrdinaryScanReads2312To2314.Stage2314.fullRuns⟩

private theorem middle2313 :
    (archivedHeadStep 2312 Rebate800OrdinaryScanReads2310To2312.packed recipe2313).any (observeHead 2313)=true :=
  lateStockEq% "Archived affine projection 2313"

private theorem block2312 : OldProjectedBlock 2312 2314 Rebate800OrdinaryScanReads2310To2312.packed Rebate800OrdinaryScanReads2312To2314.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2312To2314.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2312To2314.reads 2312 Rebate800OrdinaryScanReads2310To2312.packed
      [recipe2313,recipe2314]=some Rebate800OrdinaryScanReads2312To2314.packed from Rebate800OrdinaryScanReads2312To2314.checked)
    middle2313 final2314
private theorem final2316 : observeHead 2316 Rebate800OrdinaryScanReads2314To2316.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2316"

private def recipe2315 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2314To2316.Stage2315.overrides,Rebate800OrdinaryScanReads2314To2316.Stage2315.pieces⟩,Rebate800OrdinaryScanReads2314To2316.Stage2315.quadraticRuns⟩,Rebate800OrdinaryScanReads2314To2316.Stage2315.fullRuns⟩

private def recipe2316 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2314To2316.Stage2316.overrides,Rebate800OrdinaryScanReads2314To2316.Stage2316.pieces⟩,Rebate800OrdinaryScanReads2314To2316.Stage2316.quadraticRuns⟩,Rebate800OrdinaryScanReads2314To2316.Stage2316.fullRuns⟩

private theorem middle2315 :
    (archivedHeadStep 2314 Rebate800OrdinaryScanReads2312To2314.packed recipe2315).any (observeHead 2315)=true :=
  lateStockEq% "Archived affine projection 2315"

private theorem block2314 : OldProjectedBlock 2314 2316 Rebate800OrdinaryScanReads2312To2314.packed Rebate800OrdinaryScanReads2314To2316.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2314To2316.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2314To2316.reads 2314 Rebate800OrdinaryScanReads2312To2314.packed
      [recipe2315,recipe2316]=some Rebate800OrdinaryScanReads2314To2316.packed from Rebate800OrdinaryScanReads2314To2316.checked)
    middle2315 final2316
private theorem final2318 : observeHead 2318 Rebate800OrdinaryScanReads2316To2318.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2318"

private def recipe2317 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2316To2318.Stage2317.overrides,Rebate800OrdinaryScanReads2316To2318.Stage2317.pieces⟩,Rebate800OrdinaryScanReads2316To2318.Stage2317.quadraticRuns⟩,Rebate800OrdinaryScanReads2316To2318.Stage2317.fullRuns⟩

private def recipe2318 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2316To2318.Stage2318.overrides,Rebate800OrdinaryScanReads2316To2318.Stage2318.pieces⟩,Rebate800OrdinaryScanReads2316To2318.Stage2318.quadraticRuns⟩,Rebate800OrdinaryScanReads2316To2318.Stage2318.fullRuns⟩

private theorem middle2317 :
    (archivedHeadStep 2316 Rebate800OrdinaryScanReads2314To2316.packed recipe2317).any (observeHead 2317)=true :=
  lateStockEq% "Archived affine projection 2317"

private theorem block2316 : OldProjectedBlock 2316 2318 Rebate800OrdinaryScanReads2314To2316.packed Rebate800OrdinaryScanReads2316To2318.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2316To2318.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2316To2318.reads 2316 Rebate800OrdinaryScanReads2314To2316.packed
      [recipe2317,recipe2318]=some Rebate800OrdinaryScanReads2316To2318.packed from Rebate800OrdinaryScanReads2316To2318.checked)
    middle2317 final2318
private theorem final2320 : observeHead 2320 Rebate800OrdinaryScanReads2318To2320.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2320"

private def recipe2319 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2318To2320.Stage2319.overrides,Rebate800OrdinaryScanReads2318To2320.Stage2319.pieces⟩,Rebate800OrdinaryScanReads2318To2320.Stage2319.quadraticRuns⟩,Rebate800OrdinaryScanReads2318To2320.Stage2319.fullRuns⟩

private def recipe2320 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2318To2320.Stage2320.overrides,Rebate800OrdinaryScanReads2318To2320.Stage2320.pieces⟩,Rebate800OrdinaryScanReads2318To2320.Stage2320.quadraticRuns⟩,Rebate800OrdinaryScanReads2318To2320.Stage2320.fullRuns⟩

private theorem middle2319 :
    (archivedHeadStep 2318 Rebate800OrdinaryScanReads2316To2318.packed recipe2319).any (observeHead 2319)=true :=
  lateStockEq% "Archived affine projection 2319"

private theorem block2318 : OldProjectedBlock 2318 2320 Rebate800OrdinaryScanReads2316To2318.packed Rebate800OrdinaryScanReads2318To2320.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2318To2320.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2318To2320.reads 2318 Rebate800OrdinaryScanReads2316To2318.packed
      [recipe2319,recipe2320]=some Rebate800OrdinaryScanReads2318To2320.packed from Rebate800OrdinaryScanReads2318To2320.checked)
    middle2319 final2320
private theorem final2322 : observeHead 2322 Rebate800OrdinaryScanReads2320To2322.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2322"

private def recipe2321 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2320To2322.Stage2321.overrides,Rebate800OrdinaryScanReads2320To2322.Stage2321.pieces⟩,Rebate800OrdinaryScanReads2320To2322.Stage2321.quadraticRuns⟩,Rebate800OrdinaryScanReads2320To2322.Stage2321.fullRuns⟩

private def recipe2322 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2320To2322.Stage2322.overrides,Rebate800OrdinaryScanReads2320To2322.Stage2322.pieces⟩,Rebate800OrdinaryScanReads2320To2322.Stage2322.quadraticRuns⟩,Rebate800OrdinaryScanReads2320To2322.Stage2322.fullRuns⟩

private theorem middle2321 :
    (archivedHeadStep 2320 Rebate800OrdinaryScanReads2318To2320.packed recipe2321).any (observeHead 2321)=true :=
  lateStockEq% "Archived affine projection 2321"

private theorem block2320 : OldProjectedBlock 2320 2322 Rebate800OrdinaryScanReads2318To2320.packed Rebate800OrdinaryScanReads2320To2322.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2320To2322.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2320To2322.reads 2320 Rebate800OrdinaryScanReads2318To2320.packed
      [recipe2321,recipe2322]=some Rebate800OrdinaryScanReads2320To2322.packed from Rebate800OrdinaryScanReads2320To2322.checked)
    middle2321 final2322
private theorem final2324 : observeHead 2324 Rebate800OrdinaryScanReads2322To2324.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2324"

private def recipe2323 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2322To2324.Stage2323.overrides,Rebate800OrdinaryScanReads2322To2324.Stage2323.pieces⟩,Rebate800OrdinaryScanReads2322To2324.Stage2323.quadraticRuns⟩,Rebate800OrdinaryScanReads2322To2324.Stage2323.fullRuns⟩

private def recipe2324 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2322To2324.Stage2324.overrides,Rebate800OrdinaryScanReads2322To2324.Stage2324.pieces⟩,Rebate800OrdinaryScanReads2322To2324.Stage2324.quadraticRuns⟩,Rebate800OrdinaryScanReads2322To2324.Stage2324.fullRuns⟩

private theorem middle2323 :
    (archivedHeadStep 2322 Rebate800OrdinaryScanReads2320To2322.packed recipe2323).any (observeHead 2323)=true :=
  lateStockEq% "Archived affine projection 2323"

private theorem block2322 : OldProjectedBlock 2322 2324 Rebate800OrdinaryScanReads2320To2322.packed Rebate800OrdinaryScanReads2322To2324.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2322To2324.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2322To2324.reads 2322 Rebate800OrdinaryScanReads2320To2322.packed
      [recipe2323,recipe2324]=some Rebate800OrdinaryScanReads2322To2324.packed from Rebate800OrdinaryScanReads2322To2324.checked)
    middle2323 final2324
private theorem final2326 : observeHead 2326 Rebate800OrdinaryScanReads2324To2326.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2326"

private def recipe2325 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2324To2326.Stage2325.overrides,Rebate800OrdinaryScanReads2324To2326.Stage2325.pieces⟩,Rebate800OrdinaryScanReads2324To2326.Stage2325.quadraticRuns⟩,Rebate800OrdinaryScanReads2324To2326.Stage2325.fullRuns⟩

private def recipe2326 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2324To2326.Stage2326.overrides,Rebate800OrdinaryScanReads2324To2326.Stage2326.pieces⟩,Rebate800OrdinaryScanReads2324To2326.Stage2326.quadraticRuns⟩,Rebate800OrdinaryScanReads2324To2326.Stage2326.fullRuns⟩

private theorem middle2325 :
    (archivedHeadStep 2324 Rebate800OrdinaryScanReads2322To2324.packed recipe2325).any (observeHead 2325)=true :=
  lateStockEq% "Archived affine projection 2325"

private theorem block2324 : OldProjectedBlock 2324 2326 Rebate800OrdinaryScanReads2322To2324.packed Rebate800OrdinaryScanReads2324To2326.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2324To2326.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2324To2326.reads 2324 Rebate800OrdinaryScanReads2322To2324.packed
      [recipe2325,recipe2326]=some Rebate800OrdinaryScanReads2324To2326.packed from Rebate800OrdinaryScanReads2324To2326.checked)
    middle2325 final2326
private theorem final2328 : observeHead 2328 Rebate800OrdinaryScanReads2326To2328.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2328"

private def recipe2327 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2326To2328.Stage2327.overrides,Rebate800OrdinaryScanReads2326To2328.Stage2327.pieces⟩,Rebate800OrdinaryScanReads2326To2328.Stage2327.quadraticRuns⟩,Rebate800OrdinaryScanReads2326To2328.Stage2327.fullRuns⟩

private def recipe2328 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2326To2328.Stage2328.overrides,Rebate800OrdinaryScanReads2326To2328.Stage2328.pieces⟩,Rebate800OrdinaryScanReads2326To2328.Stage2328.quadraticRuns⟩,Rebate800OrdinaryScanReads2326To2328.Stage2328.fullRuns⟩

private theorem middle2327 :
    (archivedHeadStep 2326 Rebate800OrdinaryScanReads2324To2326.packed recipe2327).any (observeHead 2327)=true :=
  lateStockEq% "Archived affine projection 2327"

private theorem block2326 : OldProjectedBlock 2326 2328 Rebate800OrdinaryScanReads2324To2326.packed Rebate800OrdinaryScanReads2326To2328.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2326To2328.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2326To2328.reads 2326 Rebate800OrdinaryScanReads2324To2326.packed
      [recipe2327,recipe2328]=some Rebate800OrdinaryScanReads2326To2328.packed from Rebate800OrdinaryScanReads2326To2328.checked)
    middle2327 final2328
private theorem final2330 : observeHead 2330 Rebate800OrdinaryScanReads2328To2330.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2330"

private def recipe2329 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2328To2330.Stage2329.overrides,Rebate800OrdinaryScanReads2328To2330.Stage2329.pieces⟩,Rebate800OrdinaryScanReads2328To2330.Stage2329.quadraticRuns⟩,Rebate800OrdinaryScanReads2328To2330.Stage2329.fullRuns⟩

private def recipe2330 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2328To2330.Stage2330.overrides,Rebate800OrdinaryScanReads2328To2330.Stage2330.pieces⟩,Rebate800OrdinaryScanReads2328To2330.Stage2330.quadraticRuns⟩,Rebate800OrdinaryScanReads2328To2330.Stage2330.fullRuns⟩

private theorem middle2329 :
    (archivedHeadStep 2328 Rebate800OrdinaryScanReads2326To2328.packed recipe2329).any (observeHead 2329)=true :=
  lateStockEq% "Archived affine projection 2329"

private theorem block2328 : OldProjectedBlock 2328 2330 Rebate800OrdinaryScanReads2326To2328.packed Rebate800OrdinaryScanReads2328To2330.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2328To2330.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2328To2330.reads 2328 Rebate800OrdinaryScanReads2326To2328.packed
      [recipe2329,recipe2330]=some Rebate800OrdinaryScanReads2328To2330.packed from Rebate800OrdinaryScanReads2328To2330.checked)
    middle2329 final2330
private theorem final2332 : observeHead 2332 Rebate800OrdinaryScanReads2330To2332.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2332"

private def recipe2331 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2330To2332.Stage2331.overrides,Rebate800OrdinaryScanReads2330To2332.Stage2331.pieces⟩,Rebate800OrdinaryScanReads2330To2332.Stage2331.quadraticRuns⟩,Rebate800OrdinaryScanReads2330To2332.Stage2331.fullRuns⟩

private def recipe2332 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2330To2332.Stage2332.overrides,Rebate800OrdinaryScanReads2330To2332.Stage2332.pieces⟩,Rebate800OrdinaryScanReads2330To2332.Stage2332.quadraticRuns⟩,Rebate800OrdinaryScanReads2330To2332.Stage2332.fullRuns⟩

private theorem middle2331 :
    (archivedHeadStep 2330 Rebate800OrdinaryScanReads2328To2330.packed recipe2331).any (observeHead 2331)=true :=
  lateStockEq% "Archived affine projection 2331"

private theorem block2330 : OldProjectedBlock 2330 2332 Rebate800OrdinaryScanReads2328To2330.packed Rebate800OrdinaryScanReads2330To2332.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2330To2332.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2330To2332.reads 2330 Rebate800OrdinaryScanReads2328To2330.packed
      [recipe2331,recipe2332]=some Rebate800OrdinaryScanReads2330To2332.packed from Rebate800OrdinaryScanReads2330To2332.checked)
    middle2331 final2332
private theorem final2334 : observeHead 2334 Rebate800OrdinaryScanReads2332To2334.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2334"

private def recipe2333 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2332To2334.Stage2333.overrides,Rebate800OrdinaryScanReads2332To2334.Stage2333.pieces⟩,Rebate800OrdinaryScanReads2332To2334.Stage2333.quadraticRuns⟩,Rebate800OrdinaryScanReads2332To2334.Stage2333.fullRuns⟩

private def recipe2334 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2332To2334.Stage2334.overrides,Rebate800OrdinaryScanReads2332To2334.Stage2334.pieces⟩,Rebate800OrdinaryScanReads2332To2334.Stage2334.quadraticRuns⟩,Rebate800OrdinaryScanReads2332To2334.Stage2334.fullRuns⟩

private theorem middle2333 :
    (archivedHeadStep 2332 Rebate800OrdinaryScanReads2330To2332.packed recipe2333).any (observeHead 2333)=true :=
  lateStockEq% "Archived affine projection 2333"

private theorem block2332 : OldProjectedBlock 2332 2334 Rebate800OrdinaryScanReads2330To2332.packed Rebate800OrdinaryScanReads2332To2334.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2332To2334.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2332To2334.reads 2332 Rebate800OrdinaryScanReads2330To2332.packed
      [recipe2333,recipe2334]=some Rebate800OrdinaryScanReads2332To2334.packed from Rebate800OrdinaryScanReads2332To2334.checked)
    middle2333 final2334
private theorem final2336 : observeHead 2336 Rebate800OrdinaryScanReads2334To2336.packed.headWords=true :=
  lateStockEq% "Archived affine endpoint 2336"

private def recipe2335 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2334To2336.Stage2335.overrides,Rebate800OrdinaryScanReads2334To2336.Stage2335.pieces⟩,Rebate800OrdinaryScanReads2334To2336.Stage2335.quadraticRuns⟩,Rebate800OrdinaryScanReads2334To2336.Stage2335.fullRuns⟩

private def recipe2336 : FullQuadraticPlan :=
  ⟨⟨⟨Rebate800OrdinaryScanReads2334To2336.Stage2336.overrides,Rebate800OrdinaryScanReads2334To2336.Stage2336.pieces⟩,Rebate800OrdinaryScanReads2334To2336.Stage2336.quadraticRuns⟩,Rebate800OrdinaryScanReads2334To2336.Stage2336.fullRuns⟩

private theorem middle2335 :
    (archivedHeadStep 2334 Rebate800OrdinaryScanReads2332To2334.packed recipe2335).any (observeHead 2335)=true :=
  lateStockEq% "Archived affine projection 2335"

private theorem block2334 : OldProjectedBlock 2334 2336 Rebate800OrdinaryScanReads2332To2334.packed Rebate800OrdinaryScanReads2334To2336.packed observeHead :=
  OldProjectedBlock.two Rebate800OrdinaryScanReads2334To2336.block (by decide)
    (show scanReadsFullQuadratic Rebate800OrdinaryScanReads2334To2336.reads 2334 Rebate800OrdinaryScanReads2332To2334.packed
      [recipe2335,recipe2336]=some Rebate800OrdinaryScanReads2334To2336.packed from Rebate800OrdinaryScanReads2334To2336.checked)
    middle2335 final2336

private theorem chain : OldProjectedBlock 1920 2336 physicalWords1920 Rebate800OrdinaryScanReads2334To2336.packed observeHead :=
    block1920
      |>.append block1922
      |>.append block1924
      |>.append block1926
      |>.append block1928
      |>.append block1930
      |>.append block1932
      |>.append block1934
      |>.append block1936
      |>.append block1938
      |>.append block1940
      |>.append block1942
      |>.append block1944
      |>.append block1946
      |>.append block1948
      |>.append block1950
      |>.append block1952
      |>.append block1954
      |>.append block1956
      |>.append block1958
      |>.append block1960
      |>.append block1962
      |>.append block1963
      |>.append block1964
      |>.append block1965
      |>.append block1966
      |>.append block1968
      |>.append block1969
      |>.append block1970
      |>.append block1972
      |>.append block1973
      |>.append block1974
      |>.append block1976
      |>.append block1978
      |>.append block1979
      |>.append block1980
      |>.append block1981
      |>.append block1982
      |>.append block1984
      |>.append block1985
      |>.append block1986
      |>.append block1987
      |>.append block1988
      |>.append block1990
      |>.append block1991
      |>.append block1992
      |>.append block1993
      |>.append block1994
      |>.append block1995
      |>.append block1996
      |>.append block1997
      |>.append block1998
      |>.append block1999
      |>.append block2000
      |>.append block2001
      |>.append block2002
      |>.append block2003
      |>.append block2004
      |>.append block2005
      |>.append block2006
      |>.append block2007
      |>.append block2008
      |>.append block2009
      |>.append block2010
      |>.append block2011
      |>.append block2012
      |>.append block2013
      |>.append block2014
      |>.append block2015
      |>.append block2016
      |>.append block2017
      |>.append block2018
      |>.append block2019
      |>.append block2020
      |>.append block2021
      |>.append block2022
      |>.append block2023
      |>.append block2024
      |>.append block2025
      |>.append block2026
      |>.append block2027
      |>.append block2028
      |>.append block2029
      |>.append block2030
      |>.append block2031
      |>.append block2032
      |>.append block2033
      |>.append block2034
      |>.append block2035
      |>.append block2036
      |>.append block2037
      |>.append block2038
      |>.append block2039
      |>.append block2040
      |>.append block2041
      |>.append block2042
      |>.append block2043
      |>.append block2044
      |>.append block2045
      |>.append block2046
      |>.append block2047
      |>.append block2048
      |>.append block2049
      |>.append block2050
      |>.append block2051
      |>.append block2052
      |>.append block2053
      |>.append block2054
      |>.append block2055
      |>.append block2056
      |>.append block2057
      |>.append block2058
      |>.append block2059
      |>.append block2060
      |>.append block2061
      |>.append block2062
      |>.append block2063
      |>.append block2064
      |>.append block2065
      |>.append block2066
      |>.append block2067
      |>.append block2068
      |>.append block2069
      |>.append block2070
      |>.append block2071
      |>.append block2072
      |>.append block2073
      |>.append block2074
      |>.append block2075
      |>.append block2076
      |>.append block2077
      |>.append block2078
      |>.append block2079
      |>.append block2080
      |>.append block2081
      |>.append block2082
      |>.append block2083
      |>.append block2084
      |>.append block2085
      |>.append block2086
      |>.append block2087
      |>.append block2088
      |>.append block2089
      |>.append block2090
      |>.append block2091
      |>.append block2092
      |>.append block2093
      |>.append block2094
      |>.append block2095
      |>.append block2096
      |>.append block2097
      |>.append block2098
      |>.append block2099
      |>.append block2100
      |>.append block2101
      |>.append block2102
      |>.append block2103
      |>.append block2104
      |>.append block2105
      |>.append block2106
      |>.append block2107
      |>.append block2108
      |>.append block2109
      |>.append block2110
      |>.append block2111
      |>.append block2112
      |>.append block2113
      |>.append block2114
      |>.append block2115
      |>.append block2116
      |>.append block2117
      |>.append block2118
      |>.append block2119
      |>.append block2120
      |>.append block2121
      |>.append block2122
      |>.append block2123
      |>.append block2124
      |>.append block2125
      |>.append block2126
      |>.append block2127
      |>.append block2128
      |>.append block2129
      |>.append block2130
      |>.append block2131
      |>.append block2132
      |>.append block2133
      |>.append block2134
      |>.append block2135
      |>.append block2136
      |>.append block2138
      |>.append block2140
      |>.append block2142
      |>.append block2144
      |>.append block2146
      |>.append block2148
      |>.append block2150
      |>.append block2152
      |>.append block2154
      |>.append block2156
      |>.append block2158
      |>.append block2160
      |>.append block2162
      |>.append block2164
      |>.append block2166
      |>.append block2168
      |>.append block2170
      |>.append block2172
      |>.append block2174
      |>.append block2176
      |>.append block2178
      |>.append block2180
      |>.append block2182
      |>.append block2184
      |>.append block2186
      |>.append block2188
      |>.append block2190
      |>.append block2192
      |>.append block2194
      |>.append block2196
      |>.append block2198
      |>.append block2200
      |>.append block2202
      |>.append block2204
      |>.append block2206
      |>.append block2208
      |>.append block2210
      |>.append block2212
      |>.append block2214
      |>.append block2216
      |>.append block2218
      |>.append block2220
      |>.append block2222
      |>.append block2224
      |>.append block2226
      |>.append block2228
      |>.append block2230
      |>.append block2232
      |>.append block2234
      |>.append block2236
      |>.append block2238
      |>.append block2240
      |>.append block2242
      |>.append block2244
      |>.append block2246
      |>.append block2248
      |>.append block2250
      |>.append block2252
      |>.append block2254
      |>.append block2256
      |>.append block2258
      |>.append block2260
      |>.append block2262
      |>.append block2264
      |>.append block2266
      |>.append block2268
      |>.append block2270
      |>.append block2272
      |>.append block2274
      |>.append block2276
      |>.append block2278
      |>.append block2280
      |>.append block2282
      |>.append block2284
      |>.append block2286
      |>.append block2288
      |>.append block2290
      |>.append block2292
      |>.append block2294
      |>.append block2296
      |>.append block2298
      |>.append block2300
      |>.append block2302
      |>.append block2304
      |>.append block2306
      |>.append block2308
      |>.append block2310
      |>.append block2312
      |>.append block2314
      |>.append block2316
      |>.append block2318
      |>.append block2320
      |>.append block2322
      |>.append block2324
      |>.append block2326
      |>.append block2328
      |>.append block2330
      |>.append block2332
      |>.append block2334

theorem covered {n A lo hi j : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (first : 1920≤j) (last : j≤2336) :
    ∃ words : PackedState, plan.State n A lo j words.read ∧ observeHead j words.headWords=true := by
  by_cases same : j=1920
  · subst j
    exact ⟨physicalWords1920,(state_iff_stock (by decide)).mpr
      (physicalAnchor1920 large fits band scope side),initial⟩
  · exact (chain physicalAnchor1920).1 large fits band scope side j (by omega) last

#print axioms covered

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.OldChordThrough2336
