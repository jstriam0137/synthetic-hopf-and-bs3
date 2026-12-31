{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BarSigmaOrder where

-- For every b ∈ ⟨σ²,η,ν⟩ there is a ∈ π₁₆ with 2b = aν.
-- In particular, 4b vanishes integrally.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)

private module DoubledTodaValue where
  -- For a Toda bracket whose first map is killed by a degree-two
  -- self-map, shuffling gives the double as an explicit product.
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import DyadicPowers using (dyadic; natural)
  import DyadicPowers
  import NineSpectrumShuffle
  import StemSeven.EtaPre as Pre
  open IsGroupHom

  module At {ℓ m n : ℕ} {D : Pointed₀} (d : D →∙ D) (g : S₊∙ (suc ℓ) →∙ D)
    (h : S₊∙ (suc m) →∙ S₊∙ (suc ℓ)) (k : S₊∙ (suc n) →∙ S₊∙ (suc m)) where
    module J = NineSpectrumShuffle.At d g h k
    open J.R public using (InBracket)
    X = π'Gr (suc n) D
    Y = π'Gr (suc m) D
    pre = Pre.With.At.by k D
    post = π'∘∙Hom (suc n) d
    private
      module A = GroupStr (snd X)
      module B = GroupStr (snd Y)
      module U = DyadicPowers.At (Group→AbGroup X (π'-comm n {A = D}))

    module Given (conn : isConnected 3 (typ D)) (left : T.∥ J.L.Left ∥₁)
      (double : (x : fst X) → fst post x ≡ dyadic X 1 x) where
      abstract
        product : (x : fst X) → InBracket x → isInIm pre (dyadic X 1 x)
        product x w = T.map2 (λ { p (q , r , e) →
          B.inv (J.L.value p q) , presinv (snd pre) (J.L.value p q)
            ∙ cong A.inv (J.With.shuffle p q r conn)
            ∙ GroupTheory.invInv X (fst post (J.R.value q r))
            ∙ cong (fst post) e ∙ double x }) left w

        period : (a : ℕ) → ((y : fst Y) → isInKer pre (dyadic Y a y)) →
          (x : fst X) → InBracket x → dyadic X (suc a) x ≡ A.1g
        period a z x w = T.rec (A.is-set _ _) (λ { (v , e) →
          sym (U.step a x) ∙ cong (dyadic X a) (sym e) ∙ sym (natural pre a v) ∙ z v })
          (product x w)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import BinaryTowerLES using (V; module Op)
open import DyadicPowers using (dyadic)
open import StablePrecomposition using (module StableRight)
open import HopfWitnesses using (η₆₀; ν₆₁)
open import BarSigmaAxis using (sq)
open import DoubledCone using (module LevelAt)

import EtaStarChoice
import SixteenIntegral
open ST using (∣_∣₂)
open IsGroupHom

S = S₊∙ 46
d = LevelAt.two 44
module M = DoubledTodaValue.At d sq η₆₀ ν₆₁
open M public using (X; Y; pre; InBracket)

private
  module A = GroupStr (snd X)
  module B = GroupStr (snd (V 59 S))
  e = ∣ idfun∙ S ∣₂
  abstract
    left : T.∥ M.J.L.Left ∥₁
    left = Iso.fun ST.PathIdTrunc₀Iso
      (pres· (snd (StableRight.precompose 14 30 sq S)) e e
        ∙ cong₂ B._·_ (cong ∣_∣₂ (∘∙-idʳ sq)) (cong ∣_∣₂ (∘∙-idʳ sq))
        ∙ cong ∣_∣₂ EtaStarChoice.double)

    double : (x : fst X) → fst M.post x ≡ dyadic X 1 x
    double = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      pres· (snd (StableRight.precompose 19 25 u S)) e e
        ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ u)) (cong ∣_∣₂ (∘∙-idʳ u))

module R = M.Given (isConnectedSubtr 3 44 (sphereConnected 46)) left double
open R public using (product)

abstract
  four : (x : fst X) → InBracket x → dyadic X 2 x ≡ Op.1g X
  four = R.period 1 (λ y → cong (fst pre) (SixteenIntegral.Sphere.twice 28 y) ∙ pres1 (snd pre))
