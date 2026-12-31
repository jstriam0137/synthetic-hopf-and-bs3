{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRestriction where

-- The secondary conditions follow from the five defining equations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
import TowerProbeFibres as F
import ProbeFibreProjection
import ProbeRows
open import AdamsTerms using (H)
open IsGroupHom

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbeFibreProjection.On c e public
  module A = AbGroupStr (snd (H U 62))
  module B = AbGroupStr (snd (H U 63))

  M = pull 60 C.m

  private
    abstract
      after : (k : ℕ) → pull (55 Cubical.Data.Nat.+ k) (SqRed⁺ 55 k C.h) ≡ 0ₕ∙ _
      after k = SqRed⁺-natural 55 k to-G C.h ∙ cong (SqRed⁺ 55 k) low
        ∙ pres1 (snd (SqRed⁺Hom {A = U} 55 k))

  abstract
    second : SqRed⁺ 60 2 M ≡ 0ₕ∙ 62
    second = sym (SqRed⁺-natural 60 2 to-G C.m) ∙ cong (pull 62) ProbeRows.second
      ∙ pres· (snd (coHomHom∙ {G = ℤ/2} 62 to-G)) (SqRed⁺ 55 7 C.h) ProbeRows.q
      ∙ cong₂ A._+_ (after 7) tenth ∙ A.+IdL _

    zero-fourth : SqRed⁺ 60 4 M ≡ 0ₕ∙ 64
    zero-fourth = sym (SqRed⁺-natural 60 4 to-G C.m) ∙ fourth

    top : SqRed⁺ 61 2 (SqRed⁺ 60 1 M) ≡ pull 63 C.a
    top = sym (SqRed⁺-natural 61 2 to-G (SqRed⁺ 60 1 C.m)
      ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 to-G C.m))

    seventh : ∣ F.I.s ∘∙ b ∣₂ ≡ SqRed⁺ 62 1 ProbeRows.t → pull 63 C.seventh ≡ 0ₕ∙ 63
    seventh β = cong (pull 63) ProbeRows.seventh
      ∙ pres· (snd (coHomHom∙ {G = ℤ/2} 63 to-G)) (SqRed⁺ 62 1 ProbeRows.t) (SqRed⁺ 55 8 C.h)
      ∙ cong₂ B._+_ (cong (pull 63) (sym β) ∙ ninth) (after 8) ∙ B.+IdL _
