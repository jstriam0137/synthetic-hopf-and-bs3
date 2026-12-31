{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSigmaZero where

-- The graded interchange sign allows the η-test to be applied
-- in the order σζ and the filtration test in the order ζσ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (raise; iterate; module Along)
open import JoinInterchange using (normalize-many)
open import ReadSuspensions using (on-map)
open import HopfWitnesses using (σ; σ₄₆)
open import EighteenProductBound using (X)
open import EighteenSigmaBound public using (post)
open import NineteenEtaAction using (Y; by-eta)
open import SixteenEtaCube using (η₆₄)
import TwelfthStable
import EighteenProductSeparation as Test
import GradedInterchange as Sign
import IndexedSuspensions as I
open ST using (∣_∣₂)
open IsGroupHom

σ₅₇ = raise 14 7 49 σ
module L = Test.By σ₅₇
pre = L.pre
private
  module A = Stem 11
  module U = GroupStr (snd X)
  module V = GroupStr (snd Y)
  module Swap (g : S₊∙ 48 →∙ S₊∙ 37) = Sign.Square.Raised 14 7 47 36 σ g refl refl refl refl
    (fst (Along.ordinary 14 7 48 σ)) (fst (Along.ordinary 14 7 37 σ)) refl refl
    (normalize-many 14 7 49 σ) (normalize-many 14 7 38 σ)

  abstract
    down : (x : fst (A.G 40)) →
      Σ[ y ∈ π' 48 (S₊∙ 37) ] fst (iterate 47 36 16) y ≡ x
    down x = fst (fst (A.stabilize 24)) y ,
      sym (I.Classes.unpack 63 52 (fst (fst (A.stabilize 40)) y)
        (fst (iterate 47 36 16) (fst (fst (A.stabilize 24)) y)) (I.through 11 24 16 y))
        ∙ secEq (fst (A.stabilize 40)) x
      where
      y : fst (A.G 0)
      y = invEq (fst (A.stabilize 40)) x

    shorten : (x : fst (A.G 33)) →
      Σ[ y ∈ π' 48 (S₊∙ 37) ] fst (iterate 47 36 9) y ≡ x
    shorten x = fst (fst (A.stabilize 24)) y ,
      sym (I.Classes.unpack 56 45 (fst (fst (A.stabilize 33)) y)
        (fst (iterate 47 36 9) (fst (fst (A.stabilize 24)) y)) (I.through 11 24 9 y))
        ∙ secEq (fst (A.stabilize 33)) x
      where
      y : fst (A.G 0)
      y = invEq (fst (A.stabilize 33)) x

    final : (v : S₊∙ 64 →∙ S₊∙ 53) → isInKer by-eta (fst post ∣ v ∣₂)
    final v = cong ∣_∣₂ (∘∙-assoc σ₄₆ v η₆₄)
      ∙ cong (fst (π'∘∙Hom 64 σ₄₆))
        (isContr→isProp (TwelfthStable.stable 39) ∣ v ∘∙ η₆₄ ∣₂ (1π' 65))
      ∙ pres1 (snd (π'∘∙Hom 64 σ₄₆))

    point : (g : S₊∙ 48 →∙ S₊∙ 37) → Swap.left g ≡ U.1g
    point g = L.test ∣ raise 47 36 9 g ∣₂ (cong (fst by-eta) (Swap.negative-sign g 977 refl)
      ∙ presinv (snd by-eta) (Swap.right g) ∙ cong V.inv (final (raise 47 36 16 g))
      ∙ GroupTheory.inv1g Y)

    left : (y : fst (A.G 24)) → pre (fst (iterate 47 36 9) y) ≡ U.1g
    left = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong pre (on-map 47 36 9 g) ∙ point g

    right : (y : fst (A.G 24)) → isInKer post (fst (iterate 47 36 16) y)
    right = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst post) (on-map 47 36 16 g) ∙ sym (GroupTheory.invInv X _)
        ∙ cong U.inv (sym (Swap.negative-sign g 977 refl) ∙ point g)
        ∙ GroupTheory.inv1g X

abstract
  ζσ : (x : π' 57 (S₊∙ 46)) → pre x ≡ U.1g
  ζσ x = cong pre (sym (snd (shorten x))) ∙ left (fst (shorten x))

  σζ : (x : π' 64 (S₊∙ 53)) → isInKer post x
  σζ x = cong (fst post) (sym (snd (down x))) ∙ right (fst (down x))
