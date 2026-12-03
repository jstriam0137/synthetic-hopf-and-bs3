{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorInternalGrading where

-- The genuine full Milnor cobar complex preserves exact internal degree.
-- The variable ξ_n has degree 2^n-1; the property is proved for every
-- monomial and polynomial, and every tensor arity and coface.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _^_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorProjection as Projection
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorDifferential as MD
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.PolynomialGrading as Grading
import HopfInvariantOne.Algebra.CosimplicialDifferential as CD

xiDegree : ℕ → ℕ
xiDegree zero = 0
xiDegree (suc n) = suc (xiDegree n + xiDegree n)

private
  successor-double : (d : ℕ) → suc (suc (d + d)) ≡ suc d + suc d
  successor-double d = solveℕ!

  split-step : (p d e : ℕ)
    → (p + p) · d + suc (e + e) ≡ suc ((p · d + e) + (p · d + e))
  split-step p d e = solveℕ!

xiDegree-plus-one : (n : ℕ) → suc (xiDegree n) ≡ Projection.twoPower n
xiDegree-plus-one zero = refl
xiDegree-plus-one (suc n) = successor-double (xiDegree n)
  ∙ cong₂ _+_ (xiDegree-plus-one n) (xiDegree-plus-one n)

twoPower-standard : (n : ℕ) → Projection.twoPower n ≡ 2 ^ n
twoPower-standard zero = refl
twoPower-standard (suc n) = cong₂ _+_ (twoPower-standard n) (twoPower-standard n)
  ∙ cong (2 ^ n +_) (sym (Nat.+-zero (2 ^ n)))

xiDegree-standard : (n : ℕ) → suc (xiDegree n) ≡ 2 ^ n
xiDegree-standard n = xiDegree-plus-one n ∙ twoPower-standard n

degree-split : (n i : ℕ)
  → Projection.twoPower i · xiDegree n + xiDegree i ≡ xiDegree (n + i)
degree-split n zero = Nat.+-zero (xiDegree n + 0) ∙ Nat.+-zero (xiDegree n)
  ∙ sym (cong xiDegree (Nat.+-zero n))
degree-split n (suc i) = split-step (Projection.twoPower i) (xiDegree n) (xiDegree i)
  ∙ cong (λ d → suc (d + d)) (degree-split n i)
  ∙ sym (cong xiDegree (Nat.+-suc n i))

module At (arity : ℕ) where
  Variable = Fin arity × ℕ
  cost : Variable → ℕ
  cost v = xiDegree (suc (v .snd))
  module G = Grading.Construction Variable cost
  module R = G.R
  module E = Exponentiation G.Ring
  module Slots = Milnor.Slots (Fin arity)
  module Images = MC.SlotInterpretation (Fin arity)

  xi : (s : Fin arity) (n : ℕ) → G.Homogeneous (xiDegree n) .fst
  xi s zero = G.unit
  xi s (suc n) = G.generator (s , n)

  xi-underlying : (s : Fin arity) (n : ℕ) → xi s n .fst ≡ Slots.ξ s n
  xi-underlying s zero = refl
  xi-underlying s (suc n) = refl

  xiPower : (s : Fin arity) (n k : ℕ) → G.Homogeneous (Projection.twoPower k · xiDegree n) .fst
  xiPower s n k = G.power (xiDegree n) (Projection.twoPower k) (xi s n)

  xiPower-underlying : (s : Fin arity) (n k : ℕ)
    → xiPower s n k .fst ≡ Slots.ξ s n E.^ Projection.twoPower k
  xiPower-underlying s n k = G.power-underlying (xiDegree n) (Projection.twoPower k) (xi s n)
    ∙ cong (E._^ Projection.twoPower k) (xi-underlying s n)

  term : (l r : Fin arity) (n i : ℕ)
    → G.Homogeneous (Projection.twoPower i · xiDegree n + xiDegree i) .fst
  term l r n i = G.product (Projection.twoPower i · xiDegree n) (xiDegree i) (xiPower l n i) (xi r i)

  term-underlying : (l r : Fin arity) (n i : ℕ)
    → term l r n i .fst ≡ (Slots.ξ l n E.^ Projection.twoPower i) R.· Slots.ξ r i
  term-underlying l r n i = cong₂ R._·_ (xiPower-underlying l n i) (xi-underlying r i)

  term-degree : (l r : Fin arity) (n i : ℕ)
    → G.Level.discard (xiDegree (n + i)) .fst
        ((Slots.ξ l n E.^ Projection.twoPower i) R.· Slots.ξ r i) ≡ R.0r
  term-degree l r n i = cong (G.Level.discard (xiDegree (n + i)) .fst) (sym (term-underlying l r n i))
    ∙ G.cast (degree-split n i) (term l r n i) .snd

  deltaTail-degree : (l r : Fin arity) (n i : ℕ)
    → G.Level.discard (xiDegree (n + i)) .fst (Slots.deltaTail l r n i) ≡ R.0r
  deltaTail-degree l r zero i = term-degree l r zero i
  deltaTail-degree l r (suc n) i =
    IsGroupHom.pres· (G.Level.discard (xiDegree (suc n + i)) .snd)
      ((Slots.ξ l (suc n) E.^ Projection.twoPower i) R.· Slots.ξ r i) (Slots.deltaTail l r n (suc i))
    ∙ cong₂ R._+_ (term-degree l r (suc n) i)
        (subst (λ d → G.Level.discard d .fst (Slots.deltaTail l r n (suc i)) ≡ R.0r)
          (cong xiDegree (Nat.+-suc n i)) (deltaTail-degree l r n (suc i)))
    ∙ R.+IdR R.0r

  delta : (l r : Fin arity) (n : ℕ) → G.Homogeneous (xiDegree n) .fst
  delta l r n = Slots.deltaGenerator l r n ,
    subst (λ d → G.Level.discard d .fst (Slots.deltaGenerator l r n) ≡ R.0r)
      (cong xiDegree (Nat.+-zero n)) (deltaTail-degree l r n 0)

  image : (placement : MC.SlotImage (Fin arity)) (n : ℕ) → G.Homogeneous (xiDegree n) .fst
  image (MC.singleSlot s) n = xi s n
  image (MC.splitSlot l r) n = delta l r n

  image-underlying : (placement : MC.SlotImage (Fin arity)) (n : ℕ)
    → image placement n .fst ≡ Images.interpretImage placement n
  image-underlying (MC.singleSlot s) n = xi-underlying s n
  image-underlying (MC.splitSlot l r) n = refl

module Coface (n : ℕ) (position : Fin (suc (suc n))) where
  module Source = At n
  module Target = At (suc n)
  module Criterion = Grading.Map Source.Variable Target.Variable Source.cost Target.cost (Full.face n position)

  generator-condition : Criterion.GeneratorCondition
  generator-condition (s , j) = cong (Target.G.Level.discard (xiDegree (suc j)) .fst)
      (sym (Target.image-underlying (Full.placement position s) (suc j)))
    ∙ Target.image (Full.placement position s) (suc j) .snd

  module Restricted = Criterion.FromGenerators generator-condition
  open Restricted public using (hom; underlying)

Homogeneous : ℕ → ℕ → AbGroup ℓ-zero
Homogeneous d n = At.G.Homogeneous n d

face : (d n : ℕ) → Fin (suc (suc n)) → AbGroupHom (Homogeneous d n) (Homogeneous d (suc n))
face d n position = Coface.hom n position d

cofaces : (d : ℕ) → CD.Cofaces (Homogeneous d)
cofaces d .CD.Cofaces.face = face d
cofaces d .CD.Cofaces.cosimplicial n i j order x =
  kerGroup≡ (At.G.Level.discard (suc (suc n)) d) (Full.cosimplicial n i j order (x .fst))

double-zero : (d n : ℕ) (x : Homogeneous d n .fst)
  → AbGroupStr._+_ (Homogeneous d n .snd) x x ≡ AbGroupStr.0g (Homogeneous d n .snd)
double-zero d n x = kerGroup≡ (At.G.Level.discard n d) (Full.double-zero n (x .fst))

module Differential (degree : ℕ) = CD.Differential (Homogeneous degree) (cofaces degree) (double-zero degree)

d : (degree n : ℕ) → AbGroupHom (Homogeneous degree n) (Homogeneous degree (suc n))
d degree = Differential.d degree

d-squared : (degree n : ℕ) (x : Homogeneous degree n .fst)
  → d degree (suc n) .fst (d degree n .fst x) ≡ AbGroupStr.0g (Homogeneous degree (suc (suc n)) .snd)
d-squared degree = Differential.d-squared degree

d-underlying : (degree n : ℕ) (x : Homogeneous degree n .fst)
  → d degree n .fst x .fst ≡ Full.d n .fst (x .fst)
d-underlying degree n x = CD.HomSummation.preserves-sum
  (At.G.inclusion (suc n) degree) (suc (suc n))
  (λ position → face degree n position .fst x)
