{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ProjectedLayerBoundary where

-- A.4 on any specified cofiber square: a null composite on its whole
-- domain gives an actual pointed null of the suspended projected boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; suspFun; suspFun∙; north; south; merid)
import HopfInvariantOne.Geometry.CofiberCounit as C

module At {ℓ : Level} {A B X Y P Z : Pointed ℓ} (f : A →∙ B) (g : X →∙ Y)
  (u : A →∙ X) (v : B →∙ Y) (H : (a : typ A) → v .fst (f .fst a) ≡ g .fst (u .fst a))
  (q : X →∙ P) (e : P →∙ Z) where
  cofiber-map = C.cofiber-map∙ (f .fst) (g .fst) (u .fst) (v .fst) H
  boundary = suspFun∙ (q .fst) ∘∙ C.connecting∙ (g .fst)
  projected = (suspFun∙ (e .fst) ∘∙ boundary) ∘∙ cofiber-map
  module Null (h : e ∘∙ (q ∘∙ u) ≡ const∙ A Z) where
    private
      to-point : (z : Susp (typ A)) → suspFun (e .fst) (suspFun (q .fst) (suspFun (u .fst) z))
        ≡ suspFun (λ (_ : typ A) → pt Z) z
      to-point north = refl
      to-point south = refl
      to-point (merid a t) i = merid (h i .fst a) t
      collapse : (z : Susp (typ A)) → suspFun (λ (_ : typ A) → pt Z) z ≡ north
      collapse north = refl
      collapse south = sym (merid (pt Z))
      collapse (merid a t) i = merid (pt Z) (t ∧ ~ i)
      at : (z : typ (cofib∙ (f .fst))) → projected .fst z ≡ north
      at z = cong (λ s → suspFun (e .fst) (suspFun (q .fst) s))
        (funExt⁻ (C.connecting-natural (f .fst) (g .fst) (u .fst) (v .fst) H) z)
        ∙ to-point (C.connecting (f .fst) z) ∙ collapse (C.connecting (f .fst) z)
    zero : projected ≡ const∙ (cofib∙ (f .fst)) (Susp∙ (typ Z))
    zero = constantPointed≡ projected (funExt at)
