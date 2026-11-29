{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisAntipode where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
open import SyntheticGeometry.BS3.Cellular.ParametricJoinChart
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Chart (A : Type) (L : A → Type) (i : A)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Original = AP.Chart A L i shapes signs using (Equator; equivalence)
  module Reflection = Anti.Signed A L signs using (reversal; reversal-twice; antipode)

  Parameters : Type₁
  Parameters = Σ[ M ∈ (A → Type) ] ((j : A) → PT.∥ M j ≃ Bool ∥₁)

  origin-parameters : Parameters
  origin-parameters = L , signs

  signed-loop : origin-parameters ≡ origin-parameters
  signed-loop = ΣPathP (Reflection.reversal ,
    isProp→PathP (λ _ → isPropΠ (λ _ → PT.squash₁)) signs signs)

  sphere : Parameters → Type
  sphere p = F.Signed.ConeRealization A (fst p)
  pole : Parameters → Type
  pole p = fst p i
  equator : Parameters → Type
  equator p = AP.Chart.Equator A (fst p) i shapes (snd p)
  chart : (p : Parameters) → sphere p ≃ J.join (pole p) (equator p)
  chart p = AP.Chart.equivalence A (fst p) i shapes (snd p)

  equator-reflection : Original.Equator ≃ Original.Equator
  equator-reflection = pathToEquiv (cong equator signed-loop)

  module Naturality = Natural sphere pole equator chart

  abstract
    commutes : (x : F.Signed.ConeRealization A L)
      → fst Original.equivalence (fst Reflection.antipode x)
        ≡ J.join→ (Two.Swap.flip (L i) (signs i)) (fst equator-reflection) (fst Original.equivalence x)
    commutes x = Naturality.natural signed-loop x
      ∙ join-homotopy (uaβ (Two.Swap.equivalence (L i) (signs i))) (λ _ → refl)
        (fst Original.equivalence x)

    commutes-computes : (x : F.Signed.ConeRealization A L)
      → commutes x ≡ Naturality.natural signed-loop x
        ∙ join-homotopy (uaβ (Two.Swap.equivalence (L i) (signs i))) (λ _ → refl)
          (fst Original.equivalence x)
    commutes-computes x = refl

    signed-loop-twice : signed-loop ∙ signed-loop ≡ refl
    signed-loop-twice = sym (retEq projection (signed-loop ∙ signed-loop))
      ∙ cong (invEq projection) (congFunct fst signed-loop signed-loop ∙ Reflection.reversal-twice)
      ∙ retEq projection refl
      where
      projection : (origin-parameters ≡ origin-parameters) ≃ (L ≡ L)
      projection = cong fst , isEmbeddingFstΣProp (λ _ → isPropΠ (λ _ → PT.squash₁))

    equator-involution : (x : Original.Equator)
      → fst equator-reflection (fst equator-reflection x) ≡ x
    equator-involution x = sym (substComposite equator signed-loop signed-loop x)
      ∙ cong (λ p → subst equator p x) signed-loop-twice ∙ transportRefl x

module Coordinates (U : Base) (i : Axes U) =
  Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)

axis-equator-reflection : (U : Base) (i : Axes U) → AP.axis-equator U i ≃ AP.axis-equator U i
axis-equator-reflection U i = Coordinates.equator-reflection U i

coordinate-equivariant : (U : Base) (i : Axes U) (x : FlagFamily U)
  → fst (AP.coordinate-poles U i) (fst (Anti.reflection U) x)
    ≡ J.join→ (Two.Swap.flip (Signs U i) (signs-locally U i)) (fst (axis-equator-reflection U i))
      (fst (AP.coordinate-poles U i) x)
coordinate-equivariant U i = Coordinates.commutes U i
