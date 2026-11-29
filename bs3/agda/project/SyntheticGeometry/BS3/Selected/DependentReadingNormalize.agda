{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingNormalize where

-- The literal normalization word (inverse composite transport, followed
-- by a frame correction) is a complete composed reading.  The retained
-- base correction is exactly the inverse of the supplied frame path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data

module Construction {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB)
  {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : x ≡ z)
  (a : B x) (b : B y) (r : subst B p a ≡ b) (H : p ∙ q ≡ u) where
  module D = Data.Family B
  first : D.Data (x , a) (y , b)
  first = p , r
  last : D.Data (y , b) (z , subst B q b)
  last = q , refl
  correction = cong (λ v → subst B v a) H
  composite = substComposite B p q a
  mapped = cong (subst B q) r
  old = sym composite ∙ correction
  normalized : D.Data (x , a) (z , subst B q b)
  normalized = u , sym old ∙ mapped

  comparison : normalized ≡ D.compose first last
  comparison = D.assemble {s = x , a} {t = z , subst B q b} (sym H)
    (cong (_∙ mapped) (symDistr (sym composite) correction)
    ∙ sym (assoc (sym correction) composite mapped)
    ∙ cong (λ k → sym correction ∙ composite ∙ k) (rUnit mapped))

  projection : cong fst comparison ≡ sym H
  projection = refl
