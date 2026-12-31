{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module RelativeWedgeFunctional where

-- Compare the value on D with the scalar measured on a reference U.
import BinaryFrames
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import RelativeFifthRow using (H)
import PointedWedge
import AdamsTerms
open IsGroupHom using (pres1)

module On (D U : Pointed₀) (χ : AbGroupHom (H U 63) (H D 63)) where
  module A = PointedWedge.On D U
  open A using (W; left; right; glue)
  private module B = AbGroupStr (snd (H D 63))

  α : AbGroupHom (H W 63) (H D 63)
  α = addGroupHom _ _ (coHomHom∙ 63 left) (compGroupHom (coHomHom∙ 63 right) χ)

  private
    abstract
      two : (x : fst (H D 63)) → x B.+ x ≡ B.0g
      two = AdamsTerms.At.red-two D 63

  module Probe {X : Pointed₀} (p : D →∙ X) (j : U →∙ X) where
    r = glue p j
    private
      module E (n : ℕ) = Exact.Functor ℤ/2 n
      module At (n : ℕ) (u : fst (H X n)) where
        abstract
          first : coHomFun∙ n left (coHomFun∙ n r u) ≡ coHomFun∙ n p u
          first = E.compose n left r u ∙ cong (λ z → coHomFun∙ n z u) (A.first p j)
          second : coHomFun∙ n right (coHomFun∙ n r u) ≡ coHomFun∙ n j u
          second = E.compose n right r u ∙ cong (λ z → coHomFun∙ n z u) (A.second p j)

    abstract
      clear : (n : ℕ) (u : fst (H X n)) →
        coHomFun∙ n p u ≡ 0ₕ∙ n → coHomFun∙ n j u ≡ 0ₕ∙ n → coHomFun∙ n r u ≡ 0ₕ∙ n
      clear n u a b = A.classes {Y = EM∙ ℤ/2 n}
        (coHomFun∙ n r u) (0ₕ∙ n)
        (At.first n u ∙ a ∙ sym (pres1 (snd (coHomHom∙ {G = ℤ/2} n left))))
        (At.second n u ∙ b ∙ sym (pres1 (snd (coHomHom∙ {G = ℤ/2} n right))))

      value : (u : fst (H X 63)) → fst α (coHomFun∙ 63 r u) ≡
        coHomFun∙ 63 p u B.+ fst χ (coHomFun∙ 63 j u)
      value u = cong₂ B._+_ (At.first 63 u) (cong (fst χ) (At.second 63 u))

      kills : (u : fst (H X 63)) → coHomFun∙ 63 p u ≡ fst χ (coHomFun∙ 63 j u) →
        isInKer α (coHomFun∙ 63 r u)
      kills u e = value u ∙ cong (B._+ fst χ (coHomFun∙ 63 j u)) e ∙ two _

      detects : (u : fst (H X 63)) → isInKer α (coHomFun∙ 63 r u) →
        coHomFun∙ 63 p u ≡ fst χ (coHomFun∙ 63 j u)
      detects u h = BinaryFrames.ZeroSum.cancel (H D 63) two
        (coHomFun∙ 63 p u) (fst χ (coHomFun∙ 63 j u)) (sym (value u) ∙ h)
