{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarGeometricWordStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight; suc-≤-suc; pred-≤-pred; isProp≤)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Extend
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.FiniteBarGeometricGeneratorLift as Lift

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Tower; Layer)
  module At {h : ℕ} {X : Pointed₀} (t : T.Tower (3 + h) X) (range : G.Cutoffs) where
    private
      module Third = T.Layer (t .snd .snd .fst) using (module S)
      Z = PointedArrow.Cofiber Third.S.projection
      k = suc h + base
      ample : w ≤ k
      ample = ≤-trans room (≤SumRight {n = base} {k = suc h})
      module P (r : ℕ) = Bar.In range r using (B; differential; boundary; free-leading; unit-leading; positive-leading)
      module R (r : ℕ) (b : r ≤ w) = Lift.Window.At base w room {h = h} {X = X} t r b range using (A; B; C; incoming; outgoing; Splitting; choose)
    Splittings = (r : ℕ) (b : r ≤ w) → R.Splitting r b
    choose : PT.∥ Splittings ∥₁
    choose = PT.map use (finite-choice Obj (λ j → R.choose (j .fst) (within j)))
      where
      within : (j : Fin (suc w)) → j .fst ≤ w
      within j = pred-≤-pred (<ᵗ→< {n = j .fst} {m = suc w} (j .snd))
      Obj = λ (j : Fin (suc w)) → R.Splitting (j .fst) (within j)
      use : ((j : Fin (suc w)) → Obj j) → Splittings
      use f r b = subst (R.Splitting r) (isProp≤ (within j) b) (f j)
        where j = r , <→<ᵗ {n = r} {m = suc w} (suc-≤-suc b)

    module With (σ : Splittings) where
      private module L (r : ℕ) (b : r ≤ w) = Lift.Window.At.With base w room {h = h} {X = X} t r b range (σ r b) using (module Advance; module Homotopy)
      module Advance (s : ℕ)
        (f : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r (suc s)) (R.B r b))
        (g : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r s) (R.C r b))
        (square : ∀ r b x → R.outgoing r b .fst (f r b .fst x) ≡ g r b .fst (P.differential r s .fst x)) where
        private
          module G₊ (r : ℕ) (b : r ≤ w) = L.Advance r b s (f r b) (g r b) (square r b) using (generators; generator-square)
          module V (r : ℕ) (b : r ≤ w) = Extend.At.In range (suc (suc s)) k w ample Z G₊.generators r b using (extension; on-unit)
        next : ∀ r b → AbGroupHom (P.free-leading r (suc (suc s))) (R.A r b)
        next = V.extension
        module In (r : ℕ) (b : r ≤ w) where
          private module Law = Test.Differential.From range (suc s) r (R.incoming r b) (next r b) (f r b) using (module T; full-square)
          generator-square : Law.T.OnGenerators
          generator-square z = cong (R.incoming r b .fst) (V.on-unit r b z) ∙ G₊.generator-square r b z
          on-all : (∀ q l → let y = Law.T.word q l in R.incoming r b .fst (next r b .fst (P.positive-leading r (suc (suc s)) .fst y)) ≡
            f r b .fst (P.positive-leading r (suc s) .fst (P.boundary r (suc (suc s)) .fst y))) →
            (z : P.free-leading r (suc (suc s)) .fst) → R.incoming r b .fst (next r b .fst z) ≡ f r b .fst (P.differential r (suc s) .fst z)
          on-all = Law.full-square generator-square
          through-diagonal : r ≤ suc (suc s) → (z : P.free-leading r (suc (suc s)) .fst) →
            R.incoming r b .fst (next r b .fst z) ≡ f r b .fst (P.differential r (suc s) .fst z)
          through-diagonal thin = Law.T.through-diagonal thin generator-square

      module Homotopy (s : ℕ)
        (f g : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r (suc s)) (R.B r b))
        (prior : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r s) (R.B r b))
        (f' g' : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r s) (R.C r b))
        (left : ∀ r b x → R.outgoing r b .fst (f r b .fst x) ≡ f' r b .fst (P.differential r s .fst x))
        (right : ∀ r b x → R.outgoing r b .fst (g r b .fst x) ≡ g' r b .fst (P.differential r s .fst x))
        (on-boundaries : ∀ r b x → let y = P.differential r s .fst x in R.outgoing r b .fst (prior r b .fst y) ≡
          AbGroupStr._+_ (R.C r b .snd) (f' r b .fst y) (g' r b .fst y)) where
        private
          module H (r : ℕ) (b : r ≤ w) = L.Homotopy r b s (f r b) (g r b) (prior r b) (f' r b) (g' r b)
            (left r b) (right r b) (on-boundaries r b) using (generators; identity)
          module V (r : ℕ) (b : r ≤ w) = Extend.At.In range (suc s) k w ample Z H.generators r b using (extension; on-unit)
        homotopy : ∀ r b → AbGroupHom (P.free-leading r (suc s)) (R.A r b)
        homotopy = V.extension
        module In (r : ℕ) (b : r ≤ w) where
          private
            module B = AbGroupStr (R.B r b .snd)
            U = P.free-leading r (suc s)
            lhs = addGroupHom U (R.B r b) (compGroupHom (homotopy r b) (R.incoming r b)) (compGroupHom (P.differential r s) (prior r b))
            rhs = addGroupHom U (R.B r b) (f r b) (g r b)
            module Law = Test.At.Into range (suc s) r (R.B r b) lhs rhs using (OnGenerators; through-diagonal)
          on-generator : Law.OnGenerators
          on-generator z = cong (λ u → R.incoming r b .fst u B.+ prior r b .fst (P.differential r s .fst (P.unit-leading r (suc s) .fst z)))
            (V.on-unit r b z) ∙ H.identity r b z
          through-diagonal : r ≤ suc s → (z : U .fst) → lhs .fst z ≡ rhs .fst z
          through-diagonal thin = Law.through-diagonal thin on-generator
