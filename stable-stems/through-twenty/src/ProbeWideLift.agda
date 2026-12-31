{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeWideLift where

-- A family on the actual third stage of the sphere tower. All ten
-- equations hold at once on the same integral comparison fibre.

import BinaryFrames
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import TowerProbe using (G; v; x; w)
open import TowerProbeEquations using (module C; module I)
import ProbeWideEquations

private module ProbeWideTop where
  -- On the common fibre, the seventh equation identifies the top class
  -- with a reduction of an integral class.
  open import Cubical.Algebra.AbGroup.Base
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  import TowerProbeFibres as F
  open import Cubical.Data.Sigma using (Σ-syntax)
  import ProbeTopFactor
  import ProbeTopIntegral
  open import AdamsTerms using (H; module At)
  open IsGroupHom

  module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open ProbeWideEquations.On c e
    module B = AbGroupStr (snd (H U 63))
    Integral = Σ[ t ∈ (U →∙ F.I.Z) ] ∣ F.I.s ∘∙ t ∣₂ ≡ SqRed⁺ 61 2 (SqRed⁺ 60 1 M)

    private
      abstract
        equal : (x y : fst (H U 63)) → x B.+ y ≡ B.0g → y ≡ x
        equal x y z = sym (BinaryFrames.ZeroSum.cancel (H U 63) (At.red-two U 63) x y z)

    abstract
      identifies : pull 63 ProbeTopIntegral.right ≡ SqRed⁺ 61 2 (SqRed⁺ 60 1 M)
      identifies = equal (pull 63 (SqRed⁺ 61 2 ∣ w ∣₂)) (pull 63 ProbeTopIntegral.right)
        (sym (pres· (snd (coHomHom∙ {G = ℤ/2} 63 to-G)) (SqRed⁺ 61 2 ∣ w ∣₂)
          ProbeTopIntegral.right) ∙ zero-seventh)
        ∙ sym (top ∙ cong (pull 63) ProbeTopFactor.top)

      exists : T.∥ Integral ∥₁
      exists = T.map (λ { (t , d) → t ∘∙ to-G ,
        cong ∣_∣₂ (sym (∘∙-assoc F.I.s t to-G)) ∙ cong (pull 63) d ∙ identifies })
        ProbeTopIntegral.exists

open import Cubical.Data.Unit using (tt)
open import AdamsTerms using (H)
open import StableTower using (T₁₂)
open import SuspendedProjectiveClass using (K)
import ProbeIntegralEquation

import RelativeClassFamily
import ProjectiveAxisOnTower
import StableTimeline
open IsGroupHom

module Over (t : T₁₂) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open StableTimeline.Over t using (o₃; X₃)
  module J = ProjectiveAxisOnTower.Over t G x v w
  module R = J.Given ProbeIntegralEquation.first
  module A = ProbeWideEquations.On c e
  module Z = ProbeWideTop.On c e
  open A using (U; to-G; pull; M)

  j : U →∙ X₃
  j = J.j ∘∙ to-G

  module L = RelativeClassFamily.Along U M A.zero-fourth X₃ o₃ j
  open L public using (Proof)

  private
    abstract
      after : (d : ℕ) (u : X₃ →∙ K d) {b : fst (H G d)} →
        ∣ u ∘∙ J.j ∣₂ ≡ b → ∣ u ∘∙ j ∣₂ ≡ pull d b
      after d u p = cong ∣_∣₂ (sym (∘∙-assoc u J.j to-G)) ∙ cong (pull d) p

      r₀ : ∣ o₃ (0 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 46
      r₀ = after 46 (o₃ (0 , tt)) R.read₀ ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 46 to-G))

      r₁ : ∣ o₃ (1 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 49
      r₁ = after 49 (o₃ (1 , tt)) R.read₁ ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 49 to-G))

      r₂ : ∣ o₃ (2 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 53
      r₂ = after 53 (o₃ (2 , tt)) R.read₂ ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 53 to-G))

      r₃ : ∣ o₃ (3 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 54
      r₃ = after 54 (o₃ (3 , tt)) R.read₃ ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 54 to-G))

      r₄ : ∣ o₃ (4 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 55
      r₄ = after 55 (o₃ (4 , tt)) R.read₄ ∙ A.low

      r₅ : ∣ o₃ (5 , tt) ∘∙ j ∣₂ ≡ M
      r₅ = after 60 (o₃ (5 , tt)) R.read₅

      r₆ : ∣ o₃ (6 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 61
      r₆ = after 61 (o₃ (6 , tt)) R.read₆ ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 61 to-G))

      r₇ : ∣ o₃ (7 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 63
      r₇ = after 63 (o₃ (7 , tt)) R.read₇ ∙ A.zero-seventh

      r₈ : ∣ o₃ (8 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 64
      r₈ = after 64 (o₃ (8 , tt)) R.read₈ ∙ A.high

  module Given = L.Given r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈

  abstract
    exists : T.∥ Proof ∥₁
    exists = T.rec T.squash₁ Given.With.exists Z.exists
