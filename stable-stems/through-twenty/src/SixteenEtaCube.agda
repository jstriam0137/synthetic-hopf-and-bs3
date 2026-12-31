{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenEtaCube where

-- The third Hopf product is an involution in C₂₄, hence
-- even. It pairs trivially with every class in stem sixteen.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import StableStems.Range using (module Stem)

private module EvenInvolutionProduct where
  -- An involution in a cyclic group of order divisible by four
  -- is an even multiple. Composing with an involution on the left
  -- therefore gives zero wherever precomposition is additive.
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StablePrecomposition using (module StableRight)
  open IsGroupHom

  module At (s k : ℕ) {X : Pointed₀} where
    private
      n = k + s
      m = k + (s + s)
      G = π'Gr (suc n) X
      H = Stem.G s k
      B = π'Gr (suc m) X
    module With (a : S₊∙ (2 + n) →∙ X) (p : Period 2 G ∣ a ∣₂) where
      post = π'∘∙Hom (suc m) a

      abstract
        two : (x : fst H) → Period 2 B (fst post x)
        two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          send {n = 2} (StableRight.precompose s k g X) ∣ a ∣₂ p

        vanishes : (j r : ℕ) → 2 · (j · 2) ≡ suc r →
          GroupEquiv (ℤGroup/ suc r) H → (x : fst H) → Period 2 H x → isInKer post x
        vanishes j r size e x t = let v , q = Chart.divide r H e 1 (j · 2) size x t in
          cong (fst post) (sym q) ∙ homPresℤ· post v (pos (j · 2))
            ∙ multiply B (fst post v) j 2
            ∙ cong (pos j ℤ[ B ]·_) (two v) ∙ rUnitℤ· B _

import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.EtaPre as Pre using ()
open import StableStems.ClassicalLow using (first)
open import StableStems.Third using (third-stem)
open import HopfWitnesses using (η₆₂)
open import EighteenEtaReading using (η₆₃; by-eta)
import EtaStarStable
import SixteenIntegral

open ST using (∣_∣₂)

D = Stem.G 16 28
B = Stem.G 18 26
H = Stem.G 3 57
X = S₊∙ 46

pair : GroupHom D B
pair = compGroupHom EtaStarStable.by-eta by-eta

η₆₄ = suspMap 63 η₆₃
last = Pre.With.At.by η₆₃ X

private
  module A = GroupStr (snd D)
  g : GroupHom (Stem.G 1 61) H
  g = π'∘∙Hom 64 (η₆₂ ∘∙ η₆₃)
  cube : fst H
  cube = fst g ∣ η₆₄ ∣₂
  module M = EvenInvolutionProduct.At 3 57 {X}

  abstract
    order : Period 2 H cube
    order = send {n = 2} g ∣ η₆₄ ∣₂
      (Chart.period 1 (Stem.G 1 61) (first 61) ∣ η₆₄ ∣₂)

    two : (x : fst D) → Period 2 D x
    two x = cong (x A.·_) (A.·IdR x) ∙ SixteenIntegral.Sphere.twice 28 x

abstract
  twice : (x : fst D) → Period 2 B (fst pair x)
  twice x = send {n = 2} pair x (two x)

  vanishes : (x : fst D) → isInKer last (fst pair x)
  vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ∣_∣₂ (cong (_∘∙ η₆₄) (∘∙-assoc u η₆₂ η₆₃) ∙ ∘∙-assoc u (η₆₂ ∘∙ η₆₃) η₆₄)
      ∙ M.With.vanishes u (two ∣ u ∣₂) 6 23 refl (third-stem 57) cube order
