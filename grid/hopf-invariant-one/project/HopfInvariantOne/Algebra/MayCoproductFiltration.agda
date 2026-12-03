{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayCoproductFiltration where

-- The full Milnor coproduct, every coface, and the actual cobar
-- differential preserve the genuine May filtration. The proof reduces
-- arbitrary monomials through their exact binary factorization.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-reflexive)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as MP
import HopfInvariantOne.Algebra.MilnorProjection as Projection
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayFilteredMap as BinaryMap
import HopfInvariantOne.Algebra.MayFrobeniusFiltration as FrobFil
import HopfInvariantOne.Algebra.CosimplicialDifferential as CD

xiCost : ℕ → ℕ
xiCost zero = zero
xiCost (suc n) = suc (n + n)

positive-split-cost : (n i : ℕ)
  → suc (xiCost (suc n) + xiCost (suc i)) ≡ xiCost (suc n + suc i)
positive-split-cost n i = solveℕ!

split-cost : (n i : ℕ) → xiCost n + xiCost i ≤ xiCost (n + i)
split-cost zero i = ≤-refl
split-cost (suc n) zero = ≤-reflexive
  (Nat.+-zero (xiCost (suc n)) ∙ cong xiCost (sym (Nat.+-zero (suc n))))
split-cost (suc n) (suc i) = 1 , positive-split-cost n i

module At (arity : ℕ) where
  module F = Filtration.Construction arity
  module Frobenius = FrobFil.Construction arity
  module Slots = MP.Slots (Fin arity)
  module Images = MC.SlotInterpretation (Fin arity)
  module E = Exponentiation F.Ring
  module Powers = CF.Powers F.Ring

  xi : (s : Fin arity) (n : ℕ) → F.Filtered (xiCost n) .fst
  xi s zero = F.unit
  xi s (suc n) = F.monomial (xiCost (suc n)) FCM.⟦ s , n ⟧
    (≤-reflexive (F.W.weight-generator (s , n)))

  xi-underlying : (s : Fin arity) (n : ℕ) → xi s n .fst ≡ Slots.ξ s n
  xi-underlying s zero = refl
  xi-underlying s (suc n) = refl

  xiPower : (s : Fin arity) (n k : ℕ) → F.Filtered (xiCost n) .fst
  xiPower s n k = Slots.ξ s n E.^ Projection.twoPower k ,
    (cong (F.Level.discard (xiCost n) .fst)
      (Coassoc.Powers.power-as-frobenius F.Ring k (Slots.ξ s n)
       ∙ cong (Powers.frobenius k) (sym (xi-underlying s n)))
     ∙ Frobenius.frobenius k (xiCost n) .fst (xi s n) .snd)

  term : (l r : Fin arity) (n i : ℕ) → F.Filtered (xiCost n + xiCost i) .fst
  term l r n i = F.product (xiCost n) (xiCost i) (xiPower l n i) (xi r i)

  term-underlying : (l r : Fin arity) (n i : ℕ)
    → term l r n i .fst ≡ (Slots.ξ l n E.^ Projection.twoPower i) F.R.· Slots.ξ r i
  term-underlying l r n i = cong (F.R._·_ (Slots.ξ l n E.^ Projection.twoPower i)) (xi-underlying r i)

  term-bound : (l r : Fin arity) (n i : ℕ)
    → F.Level.discard (xiCost (n + i)) .fst
        ((Slots.ξ l n E.^ Projection.twoPower i) F.R.· Slots.ξ r i) ≡ F.R.0r
  term-bound l r n i = cong (F.Level.discard (xiCost (n + i)) .fst)
      (sym (term-underlying l r n i))
    ∙ F.enlarge (xiCost n + xiCost i) (xiCost (n + i)) (split-cost n i) .fst (term l r n i) .snd

  deltaTail-bound : (l r : Fin arity) (n i : ℕ)
    → F.Level.discard (xiCost (n + i)) .fst (Slots.deltaTail l r n i) ≡ F.R.0r
  deltaTail-bound l r zero i = term-bound l r zero i
  deltaTail-bound l r (suc n) i =
    IsGroupHom.pres· (F.Level.discard (xiCost (suc n + i)) .snd)
      ((Slots.ξ l (suc n) E.^ Projection.twoPower i) F.R.· Slots.ξ r i) (Slots.deltaTail l r n (suc i))
    ∙ cong₂ F.R._+_ (term-bound l r (suc n) i)
        (subst (λ bound → F.Level.discard bound .fst (Slots.deltaTail l r n (suc i)) ≡ F.R.0r)
          (cong xiCost (Nat.+-suc n i)) (deltaTail-bound l r n (suc i)))
    ∙ F.R.+IdR F.R.0r

  delta : (l r : Fin arity) (n : ℕ) → F.Filtered (xiCost n) .fst
  delta l r n = Slots.deltaGenerator l r n ,
    subst (λ bound → F.Level.discard bound .fst (Slots.deltaGenerator l r n) ≡ F.R.0r)
      (cong xiCost (Nat.+-zero n)) (deltaTail-bound l r n 0)

  image : (placement : MC.SlotImage (Fin arity)) (n : ℕ) → F.Filtered (xiCost n) .fst
  image (MC.singleSlot s) n = xi s n
  image (MC.splitSlot l r) n = delta l r n

  image-underlying : (placement : MC.SlotImage (Fin arity)) (n : ℕ)
    → image placement n .fst ≡ Images.interpretImage placement n
  image-underlying (MC.singleSlot s) n = xi-underlying s n
  image-underlying (MC.splitSlot l r) n = refl

module Coface (n : ℕ) (position : Fin (suc (suc n))) where
  module Source = Filtration.Construction n
  module Target = At (suc n)
  module Evaluation = BinaryMap.Evaluation n
  module Criterion = BinaryMap.Construction n (suc n) (Full.face n position)

  binary-bound : Criterion.BinaryBound
  binary-bound (s , j) k = cong (Target.F.Level.discard (xiCost (suc j)) .fst)
    (cong (Full.face n position .fst) (Evaluation.monomial-frobenius FCM.⟦ s , j ⟧ k)
     ∙ CF.HomPowers.preserves-frobenius (Full.face n position) k (Source.P.monomial-value FCM.⟦ s , j ⟧)
     ∙ cong (Target.Powers.frobenius k)
         (sym (Target.image-underlying (Full.placement position s) (suc j))))
    ∙ Target.Frobenius.frobenius k (xiCost (suc j)) .fst
        (Target.image (Full.placement position s) (suc j)) .snd

  module Filtered = Criterion.FromBinary binary-bound
  open Filtered public using (restrict; underlying)

Filtered : ℕ → ℕ → AbGroup ℓ-zero
Filtered p n = Filtration.Construction.Filtered n p

face : (p n : ℕ) → Fin (suc (suc n)) → AbGroupHom (Filtered p n) (Filtered p (suc n))
face p n position = Coface.restrict n position p

cofaces : (p : ℕ) → CD.Cofaces (Filtered p)
cofaces p .CD.Cofaces.face = face p
cofaces p .CD.Cofaces.cosimplicial n i j order x =
  kerGroup≡ (Filtration.Construction.Level.discard (suc (suc n)) p)
    (Full.cosimplicial n i j order (x .fst))

double-zero : (p n : ℕ) (x : Filtered p n .fst)
  → AbGroupStr._+_ (Filtered p n .snd) x x ≡ AbGroupStr.0g (Filtered p n .snd)
double-zero p n x = kerGroup≡ (Filtration.Construction.Level.discard n p) (Full.double-zero n (x .fst))

module Differential (p : ℕ) = CD.Differential (Filtered p) (cofaces p) (double-zero p)

d : (p n : ℕ) → AbGroupHom (Filtered p n) (Filtered p (suc n))
d p = Differential.d p

d-squared : (p n : ℕ) (x : Filtered p n .fst)
  → d p (suc n) .fst (d p n .fst x) ≡ AbGroupStr.0g (Filtered p (suc (suc n)) .snd)
d-squared p = Differential.d-squared p

d-underlying : (p n : ℕ) (x : Filtered p n .fst)
  → d p n .fst x .fst ≡ Full.d n .fst (x .fst)
d-underlying p n x = CD.HomSummation.preserves-sum
  (Filtration.Construction.inclusion (suc n) p) (suc (suc n))
  (λ position → face p n position .fst x)
