{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.MarkedBinaryRecognition where

-- Only the marked lift data are used: an oriented axial lift whose
-- fourth power is the nonidentity kernel element, and an edge lift
-- whose square is nonidentity.  The coordinate is then constructed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as T
import SyntheticGeometry.BS3.Octahedral.BinaryCoverRecognition as C

module Recognition {ℓ : Level} {G : Group ℓ}
  (q : GroupHom G R.rotation-group)
  (onto : (g : R.Rotation) → PT.∥ fiber (q .fst) g ∥₁)
  (exponent : (g : G .fst) → q .fst g ≡ R.identity
    → GroupStr._·_ (G .snd) g g ≡ GroupStr.1g (G .snd))
  (only : (k z : G .fst) → q .fst k ≡ R.identity → q .fst z ≡ R.identity
    → (z ≡ GroupStr.1g (G .snd) → Empty.⊥)
    → PT.∥ (k ≡ GroupStr.1g (G .snd)) ⊎ (k ≡ z) ∥₁)
  (r b : G .fst)
  (fixes : R.act (R.inverse (q .fst r)) T.pole ≡ T.pole)
  (qb : q .fst b ≡ T.edge)
  (nontrivial-square : GroupStr._·_ (G .snd) b b ≡ GroupStr.1g (G .snd) → Empty.⊥) where
  private
    module K = GroupStr (G .snd)
    module Q = IsGroupHom (q .snd)
    module Laws = GroupTheory G
    module Rot = GroupTheory R.rotation-group
    infixl 7 _*_
    _*_ = K._·_
    unit = K.1g

  z : G .fst
  z = (r * r) * (r * r)

  module Kernel (zker : q .fst z ≡ R.identity) (nontrivial : z ≡ unit → Empty.⊥) where
    zz : z * z ≡ unit
    zz = exponent z zker

    lifted-quarter : Σ[ a ∈ G .fst ] (q .fst a ≡ T.quarter) × ((a * a) * (a * a) ≡ z)
    lifted-quarter = choose (T.quarter-options (q .fst r) fixes non-square)
      where
      non-square : R.compose (q .fst r) (q .fst r) ≡ R.identity → Empty.⊥
      non-square e = nontrivial (exponent (r * r) (Q.pres· r r ∙ e))
      choose : (q .fst r ≡ T.quarter) ⊎ (q .fst r ≡ R.inverse T.quarter)
        → Σ[ a ∈ G .fst ] (q .fst a ≡ T.quarter) × ((a * a) * (a * a) ≡ z)
      choose (inl p) = r , p , refl
      choose (inr p) = K.inv r ,
        (Q.presinv r ∙ cong R.inverse p ∙ Rot.invInv T.quarter) ,
        (sym (cong₂ _*_ (Laws.invDistr r r) (Laws.invDistr r r))
          ∙ sym (Laws.invDistr (r * r) (r * r)) ∙ sym (Laws.invUniqueL zz))

    from-marked-lifts : PT.∥ Σ[ e ∈ GroupIso B.binary-octahedral-group G ]
      ((g : B.Form) → q .fst (Iso.fun (e .fst) g) ≡ R.quotient g) ∥₁
    from-marked-lifts = PT.rec PT.squash₁ choose (only (b * b) z bker zker nontrivial)
      where
      bker : q .fst (b * b) ≡ R.identity
      bker = Q.pres· b b ∙ cong₂ R.compose qb qb ∙ T.edge-square
      choose : (b * b ≡ unit) ⊎ (b * b ≡ z)
        → PT.∥ Σ[ e ∈ GroupIso B.binary-octahedral-group G ]
          ((g : B.Form) → q .fst (Iso.fun (e .fst) g) ≡ R.quotient g) ∥₁
      choose (inl p) = Empty.rec (nontrivial-square p)
      choose (inr p) = C.Recognition.recognition q onto z zker nontrivial zz
        (λ k h → only k z h zker nontrivial)
        (lifted-quarter .fst) b (lifted-quarter .snd .fst) qb (lifted-quarter .snd .snd) p
