{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdAttachingDegreeThree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (abs)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import JamesRimPrimaryLift as J
import RelativeMixedCup as M
import RelativeMixedDegree as D
import RelativeBottomCollapse as R
import ThirdMixedCupBoundary as B
import JamesQuadraticCollapse as Quadratic
import ThirdMixedDegreeThree as Three

-- The absolute degree is independent of the chosen relative lift and cup extension.
attaching-degree-three : (f : S₊∙ 5 →∙ J.Q.fib)
  (over : (s : S₊ 5) → fst (fst f s) ≡ B.α s)
  (h : M.Trivialization) (ext : M.Extension h) →
  abs (fst (D.pairing (fst ext)) (fst (R.L.A→B 4) ST.∣ f ∣₂)) ≡ 3
attaching-degree-three = Three.calibrated-degree-three Quadratic.collapse-calibration
