{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.CanonicalMarkedCharts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.EndpointMarks as E
import SyntheticGeometry.BS3.Polar.UniversalAngularNormalization as Universal
import SyntheticGeometry.BS3.Polar.AngularModel as Model
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as Marked
import SyntheticGeometry.BS3.Polar.TwoMarkedCharts as Two

module Construction (T : TwoPointSets) (perm : T .fst ≃ T .fst) where
  module A = Model.Construction T perm
  module U = Universal.Construction T
  module JH = Marked.Join (T .fst)
  Sphere = J.join (T .fst) (J.join Bool (T .fst))
  normal : Bool → Sphere
  normal b = J.inr (J.inl b)
  index : E.Index
  index = T , U.normalized
  angular : Marked.Hom (λ b → J.inl b) (E.read {T = T} U.normalized)
  angular = A.angle , λ { true → A.endpoint true ; false → A.endpoint false }
  post : Marked.Hom normal (E.endpoint index)
  post = JH.on-equivalence angular

  module From {X : Type₀} (src : Bool → X) where
    module M = Two.Marked (λ i → polar-sphere (E.base i)) src E.endpoint
    marked : Marked.Hom src normal → M.Maps
    marked f = index , Marked.compose f post
