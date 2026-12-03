{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.BinaryDualTranspose where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupHom≡; invGroupEquiv; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteCoordinateDuality as Coordinate

Dual : AbGroup ℓ-zero → AbGroup ℓ-zero
Dual H = HomAbGroup H Scalars
at-point : (H : AbGroup ℓ-zero) → H .fst → AbGroupHom (Dual H) Scalars
at-point H x = (λ f → f .fst x) , makeIsGroupHom λ _ _ → refl

module At (I : Type₀) (finite : isFinSet I) (H : AbGroup ℓ-zero)
  (chart : AbGroupEquiv H (ΠAbGroup {X = I} λ _ → Scalars)) where
  private
    module C = Coordinate.At I finite
    module D = C.From H chart
    coordinates : AbGroupHom (Dual (Dual H)) C.D.Coordinates
    coordinates .fst f i = f .fst (D.coord i)
    coordinates .snd = makeIsGroupHom λ _ _ → refl
  vector : AbGroupHom (Dual (Dual H)) H
  vector = compGroupHom coordinates (GroupEquiv→GroupHom (invGroupEquiv chart))
  computes : (f : Dual (Dual H) .fst) (u : Dual H .fst) → u .fst (vector .fst f) ≡ f .fst u
  computes f u = cong (λ z → z .fst (vector .fst f)) (sym (secEq (D.equivalence .fst) u))
    ∙ C.D.S.hom-agreement Scalars l r basis (invEq (D.equivalence .fst) u)
    ∙ cong (f .fst) (secEq (D.equivalence .fst) u)
    where
    l = compGroupHom (GroupEquiv→GroupHom D.equivalence) (at-point H (vector .fst f))
    r = compGroupHom (GroupEquiv→GroupHom D.equivalence) f
    basis : ∀ i b → l .fst (C.D.S.basis i .fst b) ≡ r .fst (C.D.S.basis i .fst b)
    basis i false = IsGroupHom.pres1 (compGroupHom (C.D.S.basis i) l .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (C.D.S.basis i) r .snd))
    basis i true = cong (λ v → v .fst (vector .fst f)) (D.on-generator i)
      ∙ funExt⁻ (secEq (chart .fst) (coordinates .fst f)) i ∙ sym (cong (f .fst) (D.on-generator i))
  module Along (B : AbGroup ℓ-zero) (cup : AbGroupHom (Dual H) (Dual B)) where
    private
      pull : AbGroupHom B (Dual (Dual H))
      pull .fst x = compGroupHom cup (at-point B x)
      pull .snd = makeIsGroupHom λ x y → GroupHom≡ (funExt λ f → IsGroupHom.pres· (cup .fst f .snd) x y)
    cap : AbGroupHom B H
    cap = compGroupHom pull vector
    paired : ∀ x u → u .fst (cap .fst x) ≡ cup .fst u .fst x
    paired x u = computes (pull .fst x) u
