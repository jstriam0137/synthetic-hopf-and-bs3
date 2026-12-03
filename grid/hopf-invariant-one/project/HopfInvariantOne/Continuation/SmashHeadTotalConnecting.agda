{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SmashHeadTotalConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (suspFun)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Cart
import HopfInvariantOne.Continuation.SplitHeadWedgeConnecting as Head
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D)
  {U W : Pointed₀} (c : U →∙ W) (t : A ⋀∙ D →∙ U) (s : A ⋀∙ D →∙ W)
  (fac : c ∘∙ t ≡ s) (V : Pointed₀) (tail : cofib∙ (c .fst) ≃∙ V) where
  private
    h = f ⋀→∙ idfun∙ C
    h′ = f ⋀→∙ idfun∙ D
    a = idfun∙ A ⋀→∙ g
    b = idfun∙ B ⋀→∙ g
    ls = sym (Grid.smash-square f g)
    module H = Head.At h h′ s a b c t ls fac V tail using (enter; connects; latch; vertex; total; attach; named-entry; entry-computes)
    module Q = Split.Construction h h′ s a b c t ls fac using (module M)
    module C₀ = Cart.At f g using (module N; vertex)
    module N = C₀.N.N using (module S; module X; comparison; connecting-square; latching)
  open H public using (enter; latch; named-entry; entry-computes)
  private δ = Cof.connecting (Q.M.M.map .fst)
  private
    at : (x : typ N.X.total) → C₀.vertex .fst x ≡ H.vertex .fst (N.comparison .fst x)
    at x = refl
    start : (x : typ N.X.total) → δ (enter (C₀.vertex .fst x)) ≡ δ (enter (H.vertex .fst (N.comparison .fst x)))
    start x = cong {x = C₀.vertex .fst x} {y = H.vertex .fst (N.comparison .fst x)} (λ a → δ (enter a)) (at x)
    mid : (x : typ N.X.total) → δ (enter (H.vertex .fst (N.comparison .fst x))) ≡ suspFun latch (Cof.connecting (H.attach .fst) (N.comparison .fst x))
    mid x = H.connects (N.comparison .fst x)
    last : (x : typ N.X.total) → suspFun latch (Cof.connecting (H.attach .fst) (N.comparison .fst x)) ≡ suspFun latch (suspFun N.latching (Cof.connecting N.X.attach x))
    last x = cong {x = Cof.connecting (N.S.attachment .fst) (N.comparison .fst x)} {y = suspFun N.latching (Cof.connecting N.X.attach x)} (suspFun latch) (λ i → N.connecting-square i .fst x)
  abstract
    connects : (x : typ N.X.total) → δ (enter (C₀.vertex .fst x)) ≡
      suspFun latch (suspFun N.latching (Cof.connecting N.X.attach x))
    connects x = start x ∙ mid x ∙ last x
