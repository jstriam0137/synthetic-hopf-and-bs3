{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module HopfRow where

-- Read a product on any binary layer. Keep the entries living in
-- the bottom degree of the two-cell cone. A singleton Sq^r after
-- this restriction makes every lift detect the product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
open import SteenrodChains using (Chain; _#_; Profile; shift; degree; weight; all)
open import SteenrodBasisCoverage using (True)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (module At)
open import FreeSteenrodLayer using (module Layer)
import AdamsDoubleReadout as Read
import HopfReader
import LiftRepresentatives
import RestrictRow
import SteenrodShift as Move
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open IsGroupHom

module Step (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P (suc b) X)
  (j : Layer.Idx P (suc b)) (u r : ℕ) (row : Chain) where
  module A = State P (suc b) X o
  module E = A.E
  module B = RestrictRow.AtLayer P b u
  private
    i = fst j
    a = shift P i
    w = r ∷ []
    t = i # w
    k = b + a
    m = b + u
    d = 2 + k
    n = suc m
    Y = A.S.next

  module AtMap (f : S₊∙ n →∙ S₊∙ d) (y : coHomRed n ℤ/2 Y) where
    module D = HopfReader.At d r n f using (module C; module Test; Detects)
    module H = D.Test A.S.q (E.fundamental i) y (E.expression u row)
      using (Boundary; Restriction; reads)

    module Given (above : d < n) (eq : weight P t ≡ u) (ok : True (all (B.test u) row))
      (only : B.retain a row ≡ t ∷ []) (bd : H.Boundary) where
      private
        module L = LiftRepresentatives.Step (suc k) m f (<→≢ above) P (suc b) X o using (lifts)

        path : Reduced.output d w ≡ suc n
        path = Stable.output-degree d w ∙ sym (+-assoc (2 + b) a (degree w))
          ∙ cong (2 + b +_) eq

      abstract
        restrict : H.Restriction
        restrict z e = R.faithful (d + r) _ _
          (R.square d r _ ∙ sym (U.word d w (≤-trans (<-weaken above) ≤-sucℕ)
            (E.fundamental i) (suc n) path ≤-refl (E.term u t) (E.C.actual u t eq))
            ∙ cong (fst (R.embed (suc n))) (sym (B.Cone.single a f z row ok t only) ∙ e)
            ∙ pres1 (snd (R.embed (suc n))) ∙ sym (pres1 (snd (R.embed (d + r)))))
          where
          module R = At.R D.C.Cofiber
          module U = Move.On {0} {suc n} {E.L} {D.C.Cofiber} (Move.pull z (suc n))

      abstract
        reads : D.Detects → (g : S₊∙ d →∙ X) → Read.At.Reads k g ST.∣ o j ∣₂ →
          (v : S₊∙ n →∙ Y) → A.S.projection ∘∙ v ≡ g ∘∙ f →
          (coHomFun∙ n v y ≡ 0ₕ∙ n → Cubical.Data.Empty.⊥)
        reads sq g nz v e = H.reads bd restrict sq g v e
          (λ z → nz (cong (coHomFun∙ d g) (sym (Read.Component.reads P (suc b) X o j)) ∙ z))

        lifts : D.Detects → (g : S₊∙ d →∙ X) → Read.At.Reads k g ST.∣ o j ∣₂ →
          T.∥ Σ[ v ∈ (S₊∙ n →∙ Y) ]
            (coHomFun∙ n v y ≡ 0ₕ∙ n → Cubical.Data.Empty.⊥) ×
            (A.S.projection ∘∙ v ≡ g ∘∙ f) ∥₁
        lifts sq g nz = T.map (λ { (v , e) → v , reads sq g nz v e , e }) (L.lifts g)
