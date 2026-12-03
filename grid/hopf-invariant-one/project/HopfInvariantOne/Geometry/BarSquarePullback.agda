{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarSquarePullback where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Pull
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Square
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Layer

-- Compare consecutive pullbacks along the specified squares.  The two
-- towers can have different coordinate windows and different proofs of
-- stability.  Their bar inputs here are already cut to the common bound.
module Pair (range : G.Cutoffs) (s k v : ℕ) (hi hi′ : v ≤ k) (lo lo′ : v ≤ suc k)
  {A B C₀ U V W : Pointed₀} (f : A →∙ B) (g : B →∙ C₀) (p : U →∙ V) (q : V →∙ W)
  (a : A →∙ U) (b : B →∙ V) (c : C₀ →∙ W)
  (lower : b ∘∙ f ≡ p ∘∙ a) (upper : c ∘∙ g ≡ q ∘∙ b) where
  private
    module M = Square.Pair f g p q a b c lower upper using (chain; module H)
    F = C.PointedArrow.Cofiber f
    P = C.PointedArrow.Cofiber p
    J = C.PointedArrow.Cofiber g
    Q = C.PointedArrow.Cofiber q
    top = Cof.Construction.map f p a b lower
    low = Cof.Construction.map g q b c upper
    module Z (r : ℕ) = Bar.In range r using (free-leading; differential)
    module D (r : ℕ) = Layer.Differential f g ℤ/2 (suc (k + r)) using (differential)
    module E (r : ℕ) = Layer.Differential p q ℤ/2 (suc (k + r)) using (differential)
  module From (high : Ext.At.Values range (suc s) k v hi′ P)
    (prior : Ext.At.Values range s (suc k) v lo′ Q) where
    private
      highRow = Ext.At.In.extension range (suc s) k v hi′ P high
      priorRow = Ext.At.In.extension range s (suc k) v lo′ Q prior
      module H = Pull.At.From range (suc s) k v hi top high using (values; module In)
      module L = Pull.At.From range s (suc k) v lo low prior using (values; module In)
      pullHigh = Ext.At.In.extension range (suc s) k v hi F H.values
      pullPrior = Ext.At.In.extension range s (suc k) v lo J L.values
    open H public using () renaming (values to next)
    open L public using () renaming (values to previous)
    Chain = (r : ℕ) (i : r ≤ v) (x : Z.free-leading r (suc s) .fst) →
      E.differential r .fst (highRow r i .fst x) ≡ priorRow r i .fst (Z.differential r s .fst x)
    abstract
      square : Chain → (r : ℕ) (i : r ≤ v) (x : Z.free-leading r (suc s) .fst) →
        D.differential r .fst (pullHigh r i .fst x) ≡ pullPrior r i .fst (Z.differential r s .fst x)
      square law r i x = cong (D.differential r .fst) (H.In.commutes r i x)
        ∙ sym (M.chain (suc (k + r)) _) ∙ cong (M.H.map (suc (suc (k + r))) .fst)
          (cong (E.differential r .fst) (cong (λ z → Ext.At.In.extension range (suc s) k v z P high r i .fst x) (isProp≤ hi hi′))
          ∙ law r i x ∙ cong (λ z → Ext.At.In.extension range s (suc k) v z Q prior r i .fst (Z.differential r s .fst x)) (isProp≤ lo′ lo))
        ∙ sym (L.In.commutes r i (Z.differential r s .fst x))
