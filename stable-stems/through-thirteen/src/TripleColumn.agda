{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleColumn where

-- With the two-point calculation in hand, the whole map Sq²
-- between these two cohomology groups is a marked isomorphism.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.PropositionalTruncation using (map)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; compGroupEquiv)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import TripleDetection using (X; Witness)
import TripleGenerator as Gen
import BinaryMaps
import TripleLoopSquare as L
import DoubleLoopColumn as D
open IsGroupHom using (pres1)

H₂₀ = AbGroup→Group (coHomRedGr 20 ℤ/2 X)
H₂₂ = AbGroup→Group (coHomRedGr 22 ℤ/2 X)

private
  module A = L.Comparison 10
  module Column = D.Attachment A.A.W.w
  p = coHomHom∙ {G = ℤ/2} 22 A.loops
  reflect = L.Pull.reflect A.loops 22 (isConnectedFunSubtr 23 11 _ A.loop-connected)

module With (w : Witness) where
  module Bottom = BinaryMaps.At H₂₀ (fst w) (Gen.nonzero w) (Gen.cases w)
  abstract
    cases : BinaryMaps.Cases H₂₂ (SqRed⁺ 20 2 (fst w))
    cases x = map (Sum.rec (λ q → inl (reflect x q)) (Sum.rec
      (λ q → Empty.rec (snd w (reflect (SqRed⁺ 20 2 (fst w)) q)))
      (λ q → inr (isInjective→isMono p reflect {x = x} {y = SqRed⁺ 20 2 (fst w)} q))))
      (Column.loops (fst p x) (fst p (SqRed⁺ 20 2 (fst w))))

  module Square = Bottom.To H₂₂ (SqRed⁺Hom 20 2) (snd w) cases
  twenty : GroupEquiv BinaryMaps.C H₂₀
  twenty = Bottom.chart
  square : GroupEquiv H₂₀ H₂₂
  square = Square.equivalence
  twenty-two : GroupEquiv BinaryMaps.C H₂₂
  twenty-two = compGroupEquiv twenty square

  computes : (x : fst H₂₀) → fst (fst square) x ≡ SqRed⁺ 20 2 x
  computes = Square.computes
