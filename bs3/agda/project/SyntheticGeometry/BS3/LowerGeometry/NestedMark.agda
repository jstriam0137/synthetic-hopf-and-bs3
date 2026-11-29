{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.NestedMark where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (πGr)
import SyntheticGeometry.BS3.LowerGeometry.CoverStabilizer as Cover

module Nested {ℓX ℓV ℓI : Level} {X : Type ℓX}
  (V : X → Type ℓV) (I : X → Type ℓI)
  (set-V : (x : X) → isSet (V x)) (set-I : (x : X) → isSet (I x))
  (forget : (x : X) → V x → I x)
  (x : X) (i : I x) (v : V x) (vi : forget x v ≡ i) where
  A = Σ X I
  a : A
  a = x , i
  Signs : A → Type (ℓ-max ℓV ℓI)
  Signs y = fiber (forget (y .fst)) (y .snd)
  signs-set : (y : A) → isSet (Signs y)
  signs-set y = isSetΣ (set-V (y .fst)) (λ _ → isProp→isSet (set-I (y .fst) _ _))
  s : Signs a
  s = v , vi
  module Outer = Cover.Cover I set-I x i using (L; inclusion)
  module Raw = Cover.Cover V set-V x v using (monodromy)
  module Inner = Cover.Cover Signs signs-set a s using (monodromy; inclusion; inclusion-lift)

  private
    projection-path : {y z : A} (p : y ≡ z) (u : Signs y)
      → subst Signs p u .fst ≡ subst V (cong fst p) (u .fst)
    projection-path {y} p u = J
      (λ z p → subst Signs p u .fst ≡ subst V (cong fst p) (u .fst))
      (cong fst (substRefl {B = Signs} u) ∙ sym (substRefl {B = V} (u .fst))) p
    projection-monodromy : (g : Outer.L .fst)
      → Inner.monodromy g .fst ≡ Raw.monodromy (Outer.inclusion .fst g)
    projection-monodromy = ST.elim (λ _ → isProp→isSet (set-V x _ _))
      (λ p → projection-path p s)

  fixed : (g : Outer.L .fst) → Raw.monodromy (Outer.inclusion .fst g) ≡ v
    → Inner.monodromy g ≡ s
  fixed g p = Σ≡Prop (λ _ → set-I x _ _) (projection-monodromy g ∙ p)

  lift : (g : Outer.L .fst) → Raw.monodromy (Outer.inclusion .fst g) ≡ v
    → fiber (Inner.inclusion .fst) g
  lift g p = Inner.inclusion-lift g (fixed g p)
