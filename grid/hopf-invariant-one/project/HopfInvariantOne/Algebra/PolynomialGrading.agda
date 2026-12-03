{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialGrading where

-- Exact homogeneous-degree subgroups of the actual polynomial HIT.
-- Their multiplication and degree-preserving maps act on the original
-- polynomials, via the proved monomial-basis equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; discreteℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialCoefficients as Coefficient
import HopfInvariantOne.Algebra.PolynomialSelection as Selection
import HopfInvariantOne.Algebra.PolynomialFilteredMap as Restricted

module Construction (I : Type₀) (onVariables : I → ℕ) where
  Monomial = FCM.FreeComMonoid I
  module D = Coefficient.Degree I onVariables
  degree : Monomial → ℕ
  degree = D.value
  module S = Selection.Construction I
  module P = S.Presentation
  Ring = CP.PolynomialRing I
  module R = CommRingStr (Ring .snd)
  module E = Exponentiation Ring

  in-degree : ℕ → Monomial → Bool
  in-degree d m with discreteℕ (degree m) d
  ... | yes _ = true
  ... | no _ = false

  in-degree-sound : (d : ℕ) (m : Monomial) → in-degree d m ≡ true → degree m ≡ d
  in-degree-sound d m selected with discreteℕ (degree m) d
  ... | yes equal = equal
  ... | no _ = Empty.rec (false≢true selected)

  in-degree-complete : (d : ℕ) (m : Monomial) → degree m ≡ d → in-degree d m ≡ true
  in-degree-complete d m equal with discreteℕ (degree m) d
  ... | yes _ = refl
  ... | no excluded = Empty.rec (excluded equal)

  module Level (d : ℕ) = S.Subset (in-degree d)

  Homogeneous : ℕ → AbGroup ℓ-zero
  Homogeneous d = Level.Group d

  inclusion : (d : ℕ) → AbGroupHom (Homogeneous d) (CommRing→AbGroup Ring)
  inclusion d = Level.inclusion d

  project : (d : ℕ) → AbGroupHom (CommRing→AbGroup Ring) (Homogeneous d)
  project d = Level.project d

  monomial : (d : ℕ) (m : Monomial) → degree m ≡ d → Homogeneous d .fst
  monomial d m equal = P.monomial-value m ,
    S.select-excluded (λ n → not (in-degree d n)) m (cong not (in-degree-complete d m equal))

  unit : Homogeneous 0 .fst
  unit = monomial 0 FCM.ε refl

  generator : (v : I) → Homogeneous (onVariables v) .fst
  generator v = monomial (onVariables v) FCM.⟦ v ⟧ refl

  product-contained : (d e : ℕ) (m n : Monomial)
    → in-degree d m ≡ true → in-degree e n ≡ true
    → in-degree (d + e) (m FCM.· n) ≡ true
  product-contained d e m n left right = in-degree-complete (d + e) (m FCM.· n)
    (cong₂ _+_ (in-degree-sound d m left) (in-degree-sound e n right))

  module Product (d e : ℕ) = S.Multiplication
    (in-degree d) (in-degree e) (in-degree (d + e)) (product-contained d e)

  product : (d e : ℕ) → Homogeneous d .fst → Homogeneous e .fst → Homogeneous (d + e) .fst
  product d e = Product.product d e

  leftLinear : (d e : ℕ) (y : Homogeneous e .fst) → AbGroupHom (Homogeneous d) (Homogeneous (d + e))
  leftLinear d e = Product.leftLinear d e

  rightLinear : (d e : ℕ) (x : Homogeneous d .fst) → AbGroupHom (Homogeneous e) (Homogeneous (d + e))
  rightLinear d e = Product.rightLinear d e

  product-underlying : (d e : ℕ) (x : Homogeneous d .fst) (y : Homogeneous e .fst)
    → product d e x y .fst ≡ x .fst R.· y .fst
  product-underlying d e x y = refl

  cast : {d e : ℕ} → d ≡ e → Homogeneous d .fst → Homogeneous e .fst
  cast p x = x .fst , subst (λ d → Level.discard d .fst (x .fst) ≡ R.0r) p (x .snd)

  power : (d k : ℕ) → Homogeneous d .fst → Homogeneous (k · d) .fst
  power d zero x = unit
  power d (suc k) x = product d (k · d) x (power d k x)

  power-underlying : (d k : ℕ) (x : Homogeneous d .fst)
    → power d k x .fst ≡ x .fst E.^ k
  power-underlying d zero x = refl
  power-underlying d (suc k) x = cong (R._·_ (x .fst)) (power-underlying d k x)

-- Ordinary generator degrees suffice to restrict a ring map to every
-- exact homogeneous subgroup. No basis-image condition is assumed for
-- general monomials: it is proved by the actual commutative-monoid HIT.
module Map (I J : Type₀) (sourceDegree : I → ℕ) (targetDegree : J → ℕ)
  (f : CommRingHom (CP.PolynomialRing I) (CP.PolynomialRing J)) where
  module Source = Construction I sourceDegree
  module Target = Construction J targetDegree

  GeneratorCondition : Type₀
  GeneratorCondition = (v : I)
    → Target.Level.discard (sourceDegree v) .fst (f .fst (CP.Polynomial.var v)) ≡ Target.R.0r

  module FromGenerators (generator : GeneratorCondition) where
    private
      condition : Source.Monomial → Type₀
      condition m = Target.Level.discard (Source.degree m) .fst (f .fst (Source.P.monomial-value m))
        ≡ Target.R.0r

      unit-condition : condition FCM.ε
      unit-condition = cong (Target.Level.discard 0 .fst) (IsCommRingHom.pres1 (f .snd))
        ∙ Target.unit .snd

      product-condition : {m n : Source.Monomial} → condition m → condition n → condition (m FCM.· n)
      product-condition {m} {n} left right =
        cong (Target.Level.discard (Source.degree m + Source.degree n) .fst)
          (IsCommRingHom.pres· (f .snd) (Source.P.monomial-value m) (Source.P.monomial-value n))
        ∙ Target.product (Source.degree m) (Source.degree n)
            (f .fst (Source.P.monomial-value m) , left)
            (f .fst (Source.P.monomial-value n) , right) .snd

    monomial-condition : (m : Source.Monomial) → condition m
    monomial-condition = FCM.ElimProp.f {B = condition}
      (Target.R.is-set _ _) generator unit-condition
      (λ {m} {n} → product-condition {m = m} {n = n})

    selected-condition : (d : ℕ) (m : Source.Monomial) → Source.in-degree d m ≡ true
      → Target.Level.discard d .fst (f .fst (Source.P.monomial-value m)) ≡ Target.R.0r
    selected-condition d m selected = subst
      (λ e → Target.Level.discard e .fst (f .fst (Source.P.monomial-value m)) ≡ Target.R.0r)
      (Source.in-degree-sound d m selected) (monomial-condition m)

    module MapAt (d : ℕ) = Restricted.Construction I J
      (Source.in-degree d) (Target.in-degree d) (CP.additiveHom f)
    module At (d : ℕ) = MapAt.Restriction d (selected-condition d)

    hom : (d : ℕ) → AbGroupHom (Source.Homogeneous d) (Target.Homogeneous d)
    hom d = At.restrict d

    underlying : (d : ℕ) (x : Source.Homogeneous d .fst) → hom d .fst x .fst ≡ f .fst (x .fst)
    underlying d x = refl
