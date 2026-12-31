{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeIntegralOnFibre where

-- On the common fibre, the seventh equation identifies the top class
-- with a reduction of an integral class.
import BinaryFrames
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbe using (G; v; w)
open import TowerProbeEquations using (module C; module I)
import TowerProbeFibres as F
import Cubical.HITs.PropositionalTruncation as T
import ProbeRestriction
import ProbeTopFactor
import ProbeTopBockstein
import ProbeTopIntegral
import ProbeRows
open import AdamsTerms using (H; module At)
open IsGroupHom

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbeRestriction.On c e
  Integral = Σ[ t ∈ (U →∙ F.I.Z) ] ∣ F.I.s ∘∙ t ∣₂ ≡ SqRed⁺ 61 2 (SqRed⁺ 60 1 M)

  private
    abstract
      coefficient : ∣ F.I.s ∘∙ b ∣₂ ≡ SqRed⁺ 62 1 ProbeRows.t
      coefficient = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
        ∙ ProbeTopBockstein.On.pull G (F.t ∘∙ v)
        ∙ cong (SqRed⁺ 62 1) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl))

      equal : (x y : fst (H U 63)) → x B.+ y ≡ B.0g → y ≡ x
      equal x y z = sym (BinaryFrames.ZeroSum.cancel (H U 63) (At.red-two U 63) x y z)

  abstract
    zero-seventh : pull 63 C.seventh ≡ 0ₕ∙ 63
    zero-seventh = seventh coefficient

    identifies : pull 63 ProbeTopIntegral.right ≡ SqRed⁺ 61 2 (SqRed⁺ 60 1 M)
    identifies = equal (pull 63 (SqRed⁺ 61 2 ∣ w ∣₂)) (pull 63 ProbeTopIntegral.right)
      (sym (pres· (snd (coHomHom∙ {G = ℤ/2} 63 to-G)) (SqRed⁺ 61 2 ∣ w ∣₂)
        ProbeTopIntegral.right) ∙ zero-seventh)
      ∙ sym (top ∙ cong (pull 63) ProbeTopFactor.top)

    exists : T.∥ Integral ∥₁
    exists = T.map (λ { (t , d) → t ∘∙ to-G ,
      cong ∣_∣₂ (sym (∘∙-assoc F.I.s t to-G)) ∙ cong (pull 63) d ∙ identifies })
      ProbeTopIntegral.exists
