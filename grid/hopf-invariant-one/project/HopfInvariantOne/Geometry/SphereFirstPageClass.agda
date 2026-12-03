{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereFirstPageClass where

-- A first lift which cannot lift further gives a nonzero class in the
-- actual cycles/boundaries quotient in filtration one. Its d₂ vanishes
-- in every continuation of the finite tower. The first stage is the
-- canonical fundamental mod-two coordinate of the specified sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Homotopy.Group.Base using (πIso)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Factors
import HopfInvariantOne.Geometry.InitialSphereKernel as First
import HopfInvariantOne.Geometry.EMHomotopySupport as Support
import HopfInvariantOne.Geometry.TowerSecondaryWindow as T
import HopfInvariantOne.Geometry.TowerFirstAbsoluteClass as Abs

module Sphere (k n : ℕ) (above : 2 + k ≤ 5 + n)
  (f : S₊∙ (5 + n) →∙ S₊∙ (2 + k)) where
  module F = First.Construction k
  module I = F.I
  A = S₊∙ (5 + n)
  X = S₊∙ (2 + k)
  Y = I.S.next
  module P = Factors.At {ℓ = ℓ-zero} (3 + n)
  LiftData = Σ[ w ∈ (A →∙ Y) ] (I.S.projection ∘∙ w ≡ f)

  module Tower {Z V W U : Pointed₀} (v : Z →∙ Y) (p₃ : V →∙ Z) (p₄ : W →∙ V) (p₅ : U →∙ W) where
    tower : T.TowerSix ℓ-zero
    tower = record { X₀ = X ; X₁ = Y ; X₂ = Z ; X₃ = V ; X₄ = W ; X₅ = U ;
      i₀ = I.S.projection ; i₁ = v ; i₂ = p₃ ; i₃ = p₄ ; i₄ = p₅ }
    module E = Abs.Stage tower n
    private
      previous = compGroupEquiv (I.S.layer-homotopy-equivalence (3 + n)) (πIso F.singleton (5 + n))
      no-incoming : isContr (πAb (3 + n) E.L₀.F .fst)
      no-incoming = isOfHLevelRespectEquiv 0 (invEquiv (previous .fst)) (Support.Support.off-degree-contractible ℤ/2
        (4 + n) (2 + k) (λ p → <-irrefl (subst (_≤ (5 + n)) p above)))

    module Lifted (w : LiftData) where
      module C = E.Class (P.cl (w .fst))
      class = C.element
      survives-d₂ = C.survives-d₂
      nonzero : ¬ (Σ[ h ∈ (A →∙ Z) ] (I.S.projection ∘∙ (v ∘∙ h) ≡ f)) → ¬ (class ≡ E.S.Hg.0g)
      nonzero cannot = C.nonzero no-incoming λ im → PT.rec (λ ())
        (λ { (h , e) → cannot (h , (cong (I.S.projection ∘∙_) e ∙ w .snd)) }) (P.factor v (w .fst) im)
