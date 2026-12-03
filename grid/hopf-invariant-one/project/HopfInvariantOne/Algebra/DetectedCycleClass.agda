{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DetectedCycleClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Bool using (true; true≢false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits

module At (c : H.ShortComplex ℓ-zero) (small : isProp (H.ShortComplex.Incoming c .fst)) where
  private module C = H.ShortComplex c using (Middle; incoming)
  private module D = H.Construction c using (Cycles; class; module Mg; module Hg; class-zero→image)
  detects : (r : AbGroupHom C.Middle ℤ/2) (z : D.Cycles .fst) → r .fst (z .fst) ≡ invEq (Bits.binary .fst) true → D.class z ≡ D.Hg.0g → ⊥
  detects r z reads p = PT.rec isProp⊥ (λ { (a , q) → true≢false (sym (secEq (Bits.binary .fst) true) ∙ cong (Bits.binary .fst .fst) (sym reads
    ∙ cong (r .fst) (sym (cong fst q) ∙ cong (C.incoming .fst) (small a _) ∙ IsGroupHom.pres1 (C.incoming .snd)) ∙ IsGroupHom.pres1 (r .snd))
    ∙ IsGroupHom.pres1 (Bits.binary .snd)) }) (D.class-zero→image z p)
