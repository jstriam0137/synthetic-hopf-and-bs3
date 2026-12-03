{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopMappingPairing where

-- The homotopy pairing associated to an actual pointed curried map.
-- Both inputs use the pinned πAb groups (absolute degrees p+2,n+2).
-- All transposes and loop shifts are specified actual maps/equivalences.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
  using (_⨂_; _⊗_; ⨂→AbGroup-elim-hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω^→)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties
  using (fromSusp→toΩ; toΩ→fromSusp; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.LoopMappingTranspose as Transpose
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.LoopPointwiseHomotopy as Pointwise

private variable ℓ : Level

module Curried {A B D : Pointed ℓ} (p n : ℕ)
  (q : A →∙ (B →∙ D ∙)) where

  module T = Transpose.Curried q

  Target : AbGroup ℓ
  Target = πAb ((2 + p) + n) D

  representative-hom : typ ((Ω^ (2 + p)) A)
    → AbGroupHom (πAb n B) Target
  representative-hom x = compGroupHom (πAbMap n (T.lifted (2 + p) .fst x))
    (GroupEquiv→GroupHom (Shift.iterated (2 + p) n D))

  right-hom : πAb p A .fst → AbGroupHom (πAb n B) Target
  right-hom = ST.rec isSetGroupHom representative-hom

  pairing : πAb p A .fst → πAb n B .fst → Target .fst
  pairing x = right-hom x .fst

  on-representatives : (x : typ ((Ω^ (2 + p)) A))
    (y : typ ((Ω^ (2 + n)) B))
    → pairing ST.∣ x ∣₂ ST.∣ y ∣₂
      ≡ Shift.iterated (2 + p) n D .fst .fst
        ST.∣ Ω^→ (2 + n) (T.lifted (2 + p) .fst x) .fst y ∣₂
  on-representatives x y = refl

  right-additive : (x : πAb p A .fst) (y z : πAb n B .fst)
    → pairing x (AbGroupStr._+_ (πAb n B .snd) y z)
      ≡ AbGroupStr._+_ (Target .snd) (pairing x y) (pairing x z)
  right-additive x = IsGroupHom.pres· (right-hom x .snd)

  private
    lifted-product : (x y : typ ((Ω^ (2 + p)) A))
      → T.lifted (2 + p) .fst (x ∙ y)
        ≡ Pointwise.pointwise-product (T.lifted (2 + p) .fst x)
            (T.lifted (2 + p) .fst y)
    lifted-product x y = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt (T.lift-product (suc p) x y))

    representative-additive : (x y : typ ((Ω^ (2 + p)) A)) (z : πAb n B .fst)
      → representative-hom (x ∙ y) .fst z
        ≡ AbGroupStr._+_ (Target .snd)
          (representative-hom x .fst z) (representative-hom y .fst z)
    representative-additive x y z =
      cong (Shift.iterated (2 + p) n D .fst .fst)
        (cong (λ f → πAbMap n f .fst z) (lifted-product x y)
          ∙ Pointwise.pointwise-product-homotopy n
              (T.lifted (2 + p) .fst x) (T.lifted (2 + p) .fst y) z)
      ∙ IsGroupHom.pres· (Shift.iterated (2 + p) n D .snd) _ _

  left-additive : (x y : πAb p A .fst) (z : πAb n B .fst)
    → pairing (AbGroupStr._+_ (πAb p A .snd) x y) z
      ≡ AbGroupStr._+_ (Target .snd) (pairing x z) (pairing y z)
  left-additive = ST.elim2
    (λ _ _ → isSetΠ λ _ → ST.isSetPathImplicit) representative-additive

  left-hom : πAb n B .fst → AbGroupHom (πAb p A) Target
  left-hom z = (λ x → pairing x z) , makeIsGroupHom (λ x y → left-additive x y z)

  tensor-hom : AbGroupHom (πAb p A ⨂ πAb n B) Target
  tensor-hom = ⨂→AbGroup-elim-hom Target (λ z → pairing (z .fst) (z .snd))
    right-additive left-additive (IsGroupHom.pres1 (right-hom _ .snd))

  tensor-on-generators : (x : πAb p A .fst) (y : πAb n B .fst)
    → tensor-hom .fst (x ⊗ y) ≡ pairing x y
  tensor-on-generators x y = refl

module Suspended {A B C : Pointed ℓ} (p n : ℕ)
  (μ : Susp∙ (A ⋀ B) →∙ C) where

  curried : A →∙ (B →∙ Ω C ∙)
  curried = Iso.inv (Smash.adjunctionIso A B (Ω C)) (fromSusp→toΩ μ)

  curried-agrees : Smash.uncurry curried ≡ fromSusp→toΩ μ
  curried-agrees = Iso.sec (Smash.adjunctionIso A B (Ω C)) (fromSusp→toΩ μ)

  suspended-agrees : toΩ→fromSusp (Smash.uncurry curried) ≡ μ
  suspended-agrees = cong toΩ→fromSusp curried-agrees ∙ Iso.sec ΩSuspAdjointIso μ

  module Raw = Curried p n curried

  Target : AbGroup ℓ
  Target = πAb ((3 + p) + n) C

  right-hom : πAb p A .fst → AbGroupHom (πAb n B) Target
  right-hom x = compGroupHom (Raw.right-hom x)
    (GroupEquiv→GroupHom (Shift.one ((2 + p) + n) C))

  pairing : πAb p A .fst → πAb n B .fst → Target .fst
  pairing x = right-hom x .fst

  right-additive : (x : πAb p A .fst) (y z : πAb n B .fst)
    → pairing x (AbGroupStr._+_ (πAb n B .snd) y z)
      ≡ AbGroupStr._+_ (Target .snd) (pairing x y) (pairing x z)
  right-additive x = IsGroupHom.pres· (right-hom x .snd)

  left-additive : (x y : πAb p A .fst) (z : πAb n B .fst)
    → pairing (AbGroupStr._+_ (πAb p A .snd) x y) z
      ≡ AbGroupStr._+_ (Target .snd) (pairing x z) (pairing y z)
  left-additive x y z =
    cong (Shift.one ((2 + p) + n) C .fst .fst) (Raw.left-additive x y z)
    ∙ IsGroupHom.pres· (Shift.one ((2 + p) + n) C .snd) _ _

  left-hom : πAb n B .fst → AbGroupHom (πAb p A) Target
  left-hom z = (λ x → pairing x z) , makeIsGroupHom (λ x y → left-additive x y z)

  tensor-hom : AbGroupHom (πAb p A ⨂ πAb n B) Target
  tensor-hom = ⨂→AbGroup-elim-hom Target (λ z → pairing (z .fst) (z .snd))
    right-additive left-additive (IsGroupHom.pres1 (right-hom _ .snd))

  tensor-on-generators : (x : πAb p A .fst) (y : πAb n B .fst)
    → tensor-hom .fst (x ⊗ y) ≡ pairing x y
  tensor-on-generators x y = refl
