{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Joined where

-- Evaluate the new cancellation on X and compare on W, using
-- exactly the two paths that define the comparison fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import TowerProbeComparison using (X)
open import PointwiseAdem using (E; add)
open import ProbeR43Square using (Bridge; y; z; square; module With)
open import ProbeR43Fibre using (module A)
import R43SecondarySquare as S
import R43Fibre
import R43JoinedSquare as J
open A using (W; D; π; to-X)
private
  null : (d : typ D) → z (fst to-X d) ≡ pt S.I.Z
  null d = cong fst (snd (fst (fst d)))

module On (h : Bridge) where
  value : typ X → E 60
  value x = J.On.value (y x) (z x) (square h x)
  defect : typ X → E 60
  defect x = add 60 J.offset (value x)

  abstract
    formula : (w : typ W) → With.defect h (fst π w) ≡ defect (fst π w)
    formula (d , p) = J.On.Over.formula (y (fst to-X d)) (z (fst to-X d)) (square h (fst to-X d))
      (cong R43Fibre.π p) (null d)
