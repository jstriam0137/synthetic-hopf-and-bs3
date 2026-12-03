{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrdinaryCutoffBarHeadAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarWordExtensionRestriction as Res
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Pull
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Square
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Map
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Ex

-- The actual upper arrow of cutoff restriction is the identity on the
-- common sphere. The lower square path is used exactly as supplied.
module At (range : G.Cutoffs) (k w v : ℕ) (narrow : v ≤ w) (cap : w ≤ k)
  (lo other : v ≤ k) {A U X : Pointed₀} (f : A →∙ X) (g : U →∙ X) (a : A →∙ U)
  (sq : idfun∙ X ∘∙ f ≡ g ∘∙ a) where
  private
    module F = Cof.PointedArrow f using (Cofiber; quotient)
    module H = Cof.PointedArrow g using (Cofiber; quotient)
    module M = Map.Construction f g a (idfun∙ X) sq using (map)
    module D = Square.Arrow f g a (idfun∙ X) sq using (augmented)
    module R = Res.At range 0 k v w narrow lo cap F.Cofiber using (restrict; module From)
  module From (u : Ext.At.Values range 0 k w cap F.Cofiber) (z : Ext.At.Values range 0 k v other H.Cofiber) where
    private
      module P = Pull.At.From range 0 k v lo M.map z using (values; module In)
      wide = Ext.At.In.extension range 0 k w cap F.Cofiber u
      aux = Ext.At.In.extension range 0 k v other H.Cofiber z
      source = Ext.At.In.extension range 0 k v lo F.Cofiber (R.restrict u)
      target = Ext.At.In.extension range 0 k v lo F.Cofiber P.values
    abstract
      augmented : (r : ℕ) (i : r ≤ v) (x : Bar.In.free-leading range r 0 .fst) →
        let d = suc (k + r) in
        coHomFun∙ {G = ℤ/2} d F.quotient (wide r (≤-trans i narrow) .fst x) ≡
        coHomFun∙ {G = ℤ/2} d H.quotient (aux r i .fst x) →
        coHomFun∙ {G = ℤ/2} d F.quotient (source r i .fst x) ≡ coHomFun∙ {G = ℤ/2} d F.quotient (target r i .fst x)
      augmented r i x agree =
        cong (coHomFun∙ {G = ℤ/2} d F.quotient) (R.From.agrees u r i x) ∙ agree ∙ sym (
        cong (coHomFun∙ {G = ℤ/2} d F.quotient) (P.In.commutes r i x) ∙ D.augmented d class ∙ Ex.Functor.identity ℤ/2 d X (coHomFun∙ {G = ℤ/2} d H.quotient class)
        ∙ cong (coHomFun∙ {G = ℤ/2} d H.quotient) (cong (λ b → Ext.At.In.extension range 0 k v b H.Cofiber z r i .fst x) (isProp≤ lo other)))
        where
        d : ℕ
        d = suc (k + r)
        class : coHomRed d ℤ/2 H.Cofiber
        class = Ext.At.In.extension range 0 k v lo H.Cofiber z r i .fst x
