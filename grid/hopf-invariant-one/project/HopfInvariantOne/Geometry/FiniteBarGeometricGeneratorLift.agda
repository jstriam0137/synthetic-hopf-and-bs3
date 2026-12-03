{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarGeometricGeneratorLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.FiniteAdamsAdditiveCycleSplitting as Split
import HopfInvariantOne.Geometry.ReducedModTwoExponent as F₂
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Algebra.BoundedComparisonGeneratorLift as Lift

module Window (base w : ℕ) (room : w ≤ base) where
  private module Towers = Stages.Window base w room using (Tower)
  module At {h : ℕ} {X : Pointed₀} (tower : Towers.Tower (3 + h) X)
    (r : ℕ) (inside : r ≤ w) (range : Graded.Cutoffs) where
    private
      module E = Exact.Window.Triple.In base w room {h = h} {X = X} tower r inside using (d; module Q)
      module D = E.Q.D using (module First; module Next)
      module Ch = Split.Window.Triple base w room {h = h} {X = X} tower r inside using (Splitting; choose)
    A = coHomRedGr E.d ℤ/2 D.First.F.Cofiber
    B = coHomRedGr (suc E.d) ℤ/2 D.First.Q.Cofiber
    C = coHomRedGr (suc (suc E.d)) ℤ/2 D.Next.Q.Cofiber
    incoming : AbGroupHom A B
    incoming = D.First.differential
    outgoing : AbGroupHom B C
    outgoing = D.Next.differential
    module P = Bar.In range r using (B; free-leading; differential; boundary-square; unit-leading; on-unit)
    module Choice = Lift.Into {A = A} {B = B} {C = C} incoming outgoing
    open Ch public using (Splitting; choose)
    module With (σ : Splitting) where
      private module L = Choice.Using (σ .fst) (σ .snd)
      -- s is the first homological index of the three-layer segment.
      module Advance (s : ℕ) (f : AbGroupHom (P.free-leading (suc s)) B)
        (g : AbGroupHom (P.free-leading s) C)
        (square : ∀ x → outgoing .fst (f .fst x) ≡ g .fst (P.differential s .fst x)) where
        private
          module U = L.Advance {U = P.free-leading (suc (suc s))} {V = P.free-leading (suc s)} {W = P.free-leading s}
            (P.differential (suc s)) (P.differential s) (P.boundary-square s) f g square
        -- Restrict the additive preimage to homogeneous unit-leading generators.
        -- The construction of σ uses only the bounded actual cofiber row.
        generators : AbGroupHom (P.B (suc (suc s))) A
        generators = compGroupHom (P.unit-leading (suc (suc s))) U.preimage
        generator-square : (z : P.B (suc (suc s)) .fst) →
          incoming .fst (generators .fst z) ≡ f .fst (P.differential (suc s) .fst (P.unit-leading (suc (suc s)) .fst z))
        generator-square z = U.boundary (P.unit-leading (suc (suc s)) .fst z)

      module Homotopy (s : ℕ) (f g : AbGroupHom (P.free-leading (suc s)) B)
        (prior : AbGroupHom (P.free-leading s) B) (f' g' : AbGroupHom (P.free-leading s) C)
        (left : ∀ x → outgoing .fst (f .fst x) ≡ f' .fst (P.differential s .fst x))
        (right : ∀ x → outgoing .fst (g .fst x) ≡ g' .fst (P.differential s .fst x))
        (on-boundaries : ∀ x → outgoing .fst (prior .fst (P.differential s .fst x)) ≡
          AbGroupStr._+_ (C .snd) (f' .fst (P.differential s .fst x)) (g' .fst (P.differential s .fst x))) where
        private module U = L.Homotopy {U = P.free-leading (suc s)} {V = P.free-leading s} (P.differential s)
                  f g prior f' g' left right on-boundaries (F₂.doubles (suc (suc E.d)) D.Next.Q.Cofiber)
        generators : AbGroupHom (P.B (suc s)) A
        generators = compGroupHom (P.unit-leading (suc s)) U.preimage
        identity : (z : P.B (suc s) .fst) → let x = P.unit-leading (suc s) .fst z in
          AbGroupStr._+_ (B .snd) (incoming .fst (generators .fst z)) (prior .fst (P.differential s .fst x)) ≡
          AbGroupStr._+_ (B .snd) (f .fst x) (g .fst x)
        identity z = U.identity (F₂.doubles (suc E.d) D.First.Q.Cofiber) (P.unit-leading (suc s) .fst z)
