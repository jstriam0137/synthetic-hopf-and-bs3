{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenCritical where

-- The two James coordinates on π_39(S^20). The signed Whitehead
-- square has Hopf invariant of absolute value two.

open import Cubical.Foundations.Prelude

private module TwentyAdem where
  -- Sq⁴ Sq¹⁶ = Sq²⁰ + Sq¹⁹ Sq¹ + Sq¹⁸ Sq² on the two-cell cone.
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

  module On (f : S₊ 39 → S₊ 20) where
    open ConeCohomologyGap.On ℤ/2 20 39 f

    abstract
      gap21 : (u : coHom 21 ℤ/2 C) → u ≡ 0ₕ 21
      gap21 = null 21 (isConnectedEM {G' = ℤ/2} 21) (isOfHLevelPlus 18 (hLevelEM ℤ/2 21))
      gap22 : (u : coHom 22 ℤ/2 C) → u ≡ 0ₕ 22
      gap22 = null 22 (isConnectedSubtr 22 1 (isConnectedEM {G' = ℤ/2} 22))
        (isOfHLevelPlus 17 (hLevelEM ℤ/2 22))
      gap36 : (u : coHom 36 ℤ/2 C) → u ≡ 0ₕ 36
      gap36 = null 36 (isConnectedSubtr 22 15 (isConnectedEM {G' = ℤ/2} 36))
        (isOfHLevelPlus 3 (hLevelEM ℤ/2 36))

    module T = Total.Construction C using (Sq; Sq-below; Sq-lifts-zero; total; ι; ι-injective; ι-zero)
    module A = AbGroupStr (snd T.total)
    module Read (u : coHom 20 ℤ/2 C) where
      module R = Adem.At.With T.total (Laws.Construction.action C)
        (Exp.At.double-zero C) (T.ι 20 u) using (cancels; read; value)
      abstract
        vanishes : _⌣_ {G'' = ℤ/2Ring} u u ≡ 0ₕ 40
        vanishes = T.ι-injective 40
          (sym (T.Sq-below 20 20 ≤-refl u ∙ cong (T.ι 40) (SqH-top 20 ≤-refl u))
            ∙ sym (A.+IdR _) ∙ cong (R.value (20 ∷ []) A.+_) (sym rest)
            ∙ R.cancels 2 ((20 ∷ []) ∷ (4 ∷ 16 ∷ []) ∷ (19 ∷ 1 ∷ []) ∷ (18 ∷ 2 ∷ []) ∷ []) refl
            ∙ sym (T.ι-zero 40))
          where
          left : R.value (4 ∷ 16 ∷ []) ≡ A.0g
          left = cong (fst (T.Sq 4))
            (T.Sq-lifts-zero 20 16 (4 , refl) u (gap36 _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 4))
          right : R.value (19 ∷ 1 ∷ []) ≡ A.0g
          right = cong (fst (T.Sq 19))
            (T.Sq-lifts-zero 20 1 (19 , refl) u (gap21 _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 19))
          last : R.value (18 ∷ 2 ∷ []) ≡ A.0g
          last = cong (fst (T.Sq 18))
            (T.Sq-lifts-zero 20 2 (18 , refl) u (gap22 _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 18))
          rest : R.read ((4 ∷ 16 ∷ []) ∷ (19 ∷ 1 ∷ []) ∷ (18 ∷ 2 ∷ []) ∷ []) ≡ A.0g
          rest = cong₂ A._+_ left (cong₂ A._+_ right (A.+IdR _ ∙ last) ∙ A.+IdL _) ∙ A.+IdL _

  abstract
    vanishes : Reduction.At.NoSquare 18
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

open Suspension.At 17 public using (first; first-invariant)
module W = B.Critical 18
private
  module I = Squares.Whitehead.Even 18 (invIso (IsoSphereJoin 19 19)) refl tt
    using (whitehead-invariant)
  module J = Suspension.Coordinate.InRange 17 (17 , refl) (17 , refl) using (coord; exact)

H = GroupHom-HopfInvariant-π' 18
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
  excludes = Reduction.At.excludes 18 TwentyAdem.vanishes

  parity : Even
  parity = even excludes

  double : isSurjective (iterate 37 18 2)
  double = onto excludes
