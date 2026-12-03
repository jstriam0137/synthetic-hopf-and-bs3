{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.MooreSquareDetection where

-- Nonzero *actual* Sq^1 in the degree-two circle attachment, via
-- the pinned mod-two cup calculation on RP^2; stable on suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.HITs.RPn.Base using (RP²)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RP2 using (H²[RP²,ℤ/2]≅ℤ/2; ℤ/2→H²[RP²,ℤ/2]→ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Rings.RP2wedgeS1 using (gen-H¹RP²-raw)
open import Cubical.Cohomology.EilenbergMacLane.Rings.RP2 using (α²≡γ)
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH; SqH-top; SqH-natural)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.IteratedTopSquare as Iterated
import HopfInvariantOne.Geometry.MooreProjectiveComparison as M

private
  a : coHom 1 ℤ/2 RP²
  a = ST.∣ gen-H¹RP²-raw ∣₂
  projective-nonzero : ¬ (SqH 1 1 ≤-refl a ≡ 0ₕ 2)
  projective-nonzero p = snotz (cong fst (sym (ℤ/2→H²[RP²,ℤ/2]→ℤ/2 fone)
    ∙ cong (H²[RP²,ℤ/2]≅ℤ/2 .fst .fst) (sym (SqH-top 1 ≤-refl a ∙ α²≡γ) ∙ p)
    ∙ IsGroupHom.pres1 (H²[RP²,ℤ/2]≅ℤ/2 .snd)))
  x = coHomFun 1 M.to-plane a
  pulls-back : coHomFun 1 M.from-plane x ≡ a
  pulls-back = cong ST.∣_∣₂ (M.on-degree-one (hLevelEM ℤ/2 1) gen-H¹RP²-raw)
  nz : ¬ (SqH 1 1 ≤-refl x ≡ 0ₕ 2)
  nz p = projective-nonzero (cong (SqH 1 1 ≤-refl) (sym pulls-back)
    ∙ sym (SqH-natural M.from-plane 1 1 ≤-refl x) ∙ cong (coHomFun 2 M.from-plane) p)

original : Witness (cofib∙ M.twice) 1 1 ≤-refl
original = Iterated.unreduced (cofib∙ M.twice) 0 1 ≤-refl x nz

module Attachment = Iterated.SphereMap 0 0 M.twice
module Suspended = Attachment.Square 1 1 ≤-refl original
