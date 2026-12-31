{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenCritical where

-- The two James coordinates on π_35(S^18). The signed Whitehead
-- square has Hopf invariant of absolute value two.

open import Cubical.Foundations.Prelude

private module EighteenAdem where
  -- Sq² Sq¹⁶ = Sq¹⁸ + Sq¹⁷ Sq¹ on the two-cell cone.
  open import Cubical.Foundations.HLevels using (isOfHLevelPlus)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  import ConeCohomologyGap
  import CriticalSquareReduction as Reduction
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.HITs.Sn using (S₊)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
  open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
  open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Laws
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Algebra.AdemWordCancellation as Adem

  module On (f : S₊ 35 → S₊ 18) where
    open ConeCohomologyGap.On ℤ/2 18 35 f

    abstract
      gap19 : (u : coHom 19 ℤ/2 C) → u ≡ 0ₕ 19
      gap19 = null 19 (isConnectedEM {G' = ℤ/2} 19) (isOfHLevelPlus 16 (hLevelEM ℤ/2 19))
      gap34 : (u : coHom 34 ℤ/2 C) → u ≡ 0ₕ 34
      gap34 = null 34 (isConnectedSubtr 20 15 (isConnectedEM {G' = ℤ/2} 34))
        (isOfHLevelPlus 1 (hLevelEM ℤ/2 34))

    module T = Total.Construction C using (Sq; Sq-below; Sq-lifts-zero; total; ι; ι-injective; ι-zero)
    module A = AbGroupStr (snd T.total)
    module Read (u : coHom 18 ℤ/2 C) where
      module R = Adem.At.With T.total (Laws.Construction.action C)
        (Exp.At.double-zero C) (T.ι 18 u) using (cancels; read; value)
      abstract
        vanishes : _⌣_ {G'' = ℤ/2Ring} u u ≡ 0ₕ 36
        vanishes = T.ι-injective 36
          (sym (T.Sq-below 18 18 ≤-refl u ∙ cong (T.ι 36) (SqH-top 18 ≤-refl u))
            ∙ sym (A.+IdR _) ∙ cong (R.value (18 ∷ []) A.+_) (sym rest)
            ∙ R.cancels 2 ((18 ∷ []) ∷ (2 ∷ 16 ∷ []) ∷ (17 ∷ 1 ∷ []) ∷ []) refl
            ∙ sym (T.ι-zero 36))
          where
          left : R.value (2 ∷ 16 ∷ []) ≡ A.0g
          left = cong (fst (T.Sq 2))
            (T.Sq-lifts-zero 18 16 (2 , refl) u (gap34 _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 2))
          right : R.value (17 ∷ 1 ∷ []) ≡ A.0g
          right = cong (fst (T.Sq 17))
            (T.Sq-lifts-zero 18 1 (17 , refl) u (gap19 _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 17))
          rest : R.read ((2 ∷ 16 ∷ []) ∷ (17 ∷ 1 ∷ []) ∷ []) ≡ A.0g
          rest = cong₂ A._+_ left (A.+IdR _ ∙ right) ∙ A.+IdL _

  abstract
    vanishes : Reduction.At.NoSquare 16
    vanishes f u nz = nz (On.Read.vanishes f u)

open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int using (abs)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
import HopfKernel.WhiteheadSquare as Squares
import HopfKernel.Brunerie as B
import SuspendedHopfInvariant as Suspension
import CriticalHopfParity as Parity

open Suspension.At 15 public using (first; first-invariant)
module W = B.Critical 16
private
  module I = Squares.Whitehead.Even 16 (invIso (IsoSphereJoin 17 17)) refl tt
    using (whitehead-invariant)
  module J = Suspension.Coordinate.InRange 15 (15 , refl) (15 , refl) using (coord; exact)

H = GroupHom-HopfInvariant-π' 16
x = W.square
A = W.G

abstract
  absolute : abs (fst H x) ≡ 2
  absolute = I.whitehead-invariant

open Parity.At first W.E H x absolute first-invariant J.coord J.exact
  W.suspension-onto W.multiple→kernel W.kernel→multiple public
  using (NoOne; Even; even; onto; lift-zero; cancel; module Detect)

open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import SuspensionComposition using (iterate)

import CriticalSquareReduction as Reduction

abstract
  excludes : NoOne
  excludes = Reduction.At.excludes 16 EighteenAdem.vanishes

  parity : Even
  parity = even excludes

  double : isSurjective (iterate 33 16 2)
  double = onto excludes
