{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.ProductExtensionLifting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism

module Pair {ℓG ℓX ℓY ℓZ ℓA ℓB ℓC : Level} {G : Group ℓG}
  {x : ExtensionData G ℓX ℓA} {y : ExtensionData G ℓY ℓB} {z : ExtensionData G ℓZ ℓC}
  (p : ExtensionMap x y idGroupHom) (q : ExtensionMap x z idGroupHom)
  (join : coeff y .fst → coeff z .fst → coeff x .fst)
  (left : (a : coeff y .fst) (b : coeff z .fst)
    → map-total p .fst (vert x .fst (join a b)) ≡ vert y .fst a)
  (right : (a : coeff y .fst) (b : coeff z .fst)
    → map-total q .fst (vert x .fst (join a b)) ≡ vert z .fst b)
  (onto : (g : G .fst) → PT.∥ fiber (proj x .fst) g ∥₁) where
  private
    module G = GroupStr (G .snd)
    module X = GroupStr (total x .snd)
    module Y = GroupStr (total y .snd)
    module Z = GroupStr (total z .snd)
    module XQ = IsGroupHom (proj x .snd)
    module YQ = IsGroupHom (proj y .snd)
    module ZQ = IsGroupHom (proj z .snd)
    module PH = IsGroupHom (map-total p .snd)
    module QH = IsGroupHom (map-total q .snd)

  simultaneous : (g : G .fst) (a : total y .fst) (b : total z .fst)
    → proj y .fst a ≡ g → proj z .fst b ≡ g
    → PT.∥ Σ[ s ∈ total x .fst ] (proj x .fst s ≡ g)
      × (map-total p .fst s ≡ a) × (map-total q .fst s ≡ b) ∥₁
  simultaneous g a b ha hb = PT.map correct (onto g)
    where
    correct : fiber (proj x .fst) g
      → Σ[ s ∈ total x .fst ] (proj x .fst s ≡ g)
        × (map-total p .fst s ≡ a) × (map-total q .fst s ≡ b)
    correct (s , over) = X._·_ (vert x .fst (join ca cb)) s ,
      (XQ.pres· _ _ ∙ cong₂ G._·_ (over-unit x (join ca cb)) over ∙ G.·IdL g) ,
      (PH.pres· _ _ ∙ cong (λ v → Y._·_ v ps) (left ca cb ∙ ea)
        ∙ sym (Y.·Assoc a (Y.inv ps) ps)
        ∙ cong (Y._·_ a) (Y.·InvL ps) ∙ Y.·IdR a) ,
      (QH.pres· _ _ ∙ cong (λ v → Z._·_ v qs) (right ca cb ∙ eb)
        ∙ sym (Z.·Assoc b (Z.inv qs) qs)
        ∙ cong (Z._·_ b) (Z.·InvL qs) ∙ Z.·IdR b)
      where
      ps = map-total p .fst s
      qs = map-total q .fst s
      da = Y._·_ a (Y.inv ps)
      db = Z._·_ b (Z.inv qs)
      da-zero = YQ.pres· a (Y.inv ps)
        ∙ cong₂ G._·_ ha (YQ.presinv ps ∙ cong G.inv (map-proj p s ∙ over)) ∙ G.·InvR g
      db-zero = ZQ.pres· b (Z.inv qs)
        ∙ cong₂ G._·_ hb (ZQ.presinv qs ∙ cong G.inv (map-proj q s ∙ over)) ∙ G.·InvR g
      ca = fiber-at-unit y da da-zero .fst
      ea = fiber-at-unit y da da-zero .snd
      cb = fiber-at-unit z db db-zero .fst
      eb = fiber-at-unit z db db-zero .snd
