{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeWideTail where

-- The fixed comparison fibre satisfies the seventh match for free.
-- The high tail starts in degree 61.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import ProbeWideMark using (W; to-G; π)
open import MarkedHighNull using (B; pair)
open import TowerProbe using (v)
open import TowerProbeComparison using (c)
open import ProbeHighResidual using (Tail)
import ProbeInputAlong
import ProbeTailAlignment

line : W →∙ B
line = pair (c ∘∙ π) (v ∘∙ to-G)
private module A = ProbeTailAlignment.On to-G line using (Match; tail)

abstract
  rows : A.Match
  rows y (0 , tt) = ProbeInputAlong.rows (fst π y) (snd y) (0 , tt)
  rows y (1 , tt) = refl
  rows y (2 , tt) = ProbeInputAlong.rows (fst π y) (snd y) (2 , tt)
  rows y (3 , tt) = ProbeInputAlong.rows (fst π y) (snd y) (3 , tt)
  rows y (4 , tt) = ProbeInputAlong.rows (fst π y) (snd y) (4 , tt)

tail : W →∙ Tail
tail = A.tail
