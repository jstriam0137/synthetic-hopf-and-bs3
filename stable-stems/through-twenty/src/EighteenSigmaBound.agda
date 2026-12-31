{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSigmaBound where

-- Put the seventh-stem factor on the left. The two odd degrees
-- introduce a minus sign, which disappears in the zero test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (raise; iterate; module Along)
open import JoinInterchange using (normalize-many)
open import ReadSuspensions using (on-map)
open import HopfWitnesses using (σ; σ₄₆)
open import TowerEstimate using (Separated)
open import EighteenProductBound using (X; module In)
import GradedInterchange as Sign
import IndexedSuspensions as I
open ST using (∣_∣₂)
open IsGroupHom

post = π'∘∙Hom 63 σ₄₆
private
  module A = Stem 11
  module U = GroupStr (snd X)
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

module For {G : Group₀} (f : GroupHom X G) (sep : Separated f) where
  open In f sep using (d; products)
  private
    module V = GroupStr (snd G)
    abstract
      raised : (y : π' 48 (S₊∙ 37)) → isInKer d (fst post (fst (iterate 47 36 16) y))
      raised = ST.elim (λ _ → isProp→isSet (V.is-set _ _)) λ g →
        cong (fst d) (cong (fst post) (on-map 47 36 16 g) ∙ sym (GroupTheory.invInv X _)
          ∙ cong U.inv (sym (Swap.negative-sign g 977 refl)))
        ∙ presinv (snd d) (Swap.left g) ∙ cong V.inv (products (raise 14 7 49 σ) ∣ raise 47 36 9 g ∣₂) ∙ GroupTheory.inv1g G

  abstract
    sigma : (x : π' 64 (S₊∙ 53)) → isInKer d (fst post x)
    sigma x = cong (λ z → fst d (fst post z)) (sym (snd (down x))) ∙ raised (fst (down x))
