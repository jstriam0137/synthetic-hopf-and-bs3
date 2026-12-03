{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMGradedReadDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ; isSetℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; makeIsGroupHom; compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; substℕ-coHom)
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as T

module At (X : Type₀) (G : AbGroup ℓ-zero) (t : ℕ) (γ : AbGroupHom (coHomGr t ℤ/2 X) G) where
  module R = T.Tag.Read X G using (Coordinates; read)
  module A = AbGroupStr (G .snd)
  private
    select : (d : ℕ) → Dec (d ≡ t) → AbGroupHom (coHomGr d ℤ/2 X) G
    select d (yes e) = compGroupHom (GroupEquiv→GroupHom (substℕ-coHom e)) γ
    select d (no _) = (λ _ → A.0g) , makeIsGroupHom λ _ _ → sym (A.+IdL A.0g)
  graded : R.Coordinates
  graded d = select d (discreteℕ d t)
  matches : (x : coHom t ℤ/2 X) → graded t .fst x ≡ γ .fst x
  matches x with discreteℕ t t
  ... | no ne = Empty.rec (ne refl)
  ... | yes e = cong (γ .fst) (cong (λ q → subst (λ d → coHom d ℤ/2 X) q x) (isSetℕ t t e refl) ∙ transportRefl x)
  elsewhere : (d : ℕ) → ¬ (d ≡ t) → (x : coHom d ℤ/2 X) → graded d .fst x ≡ A.0g
  elsewhere d ne x with discreteℕ d t
  ... | no _ = refl
  ... | yes e = Empty.rec (ne e)
