{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DyadicSummand where

-- Turn a splitting with a torsion-free complement at 2 into
-- coordinates on the actual kernel of a power of two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; _^_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ChosenCharts using (_⊕_)
open import DyadicScale using (doubles)
open import DyadicPowers using (dyadic)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
import ReadPrimary

associate : {A B C : Group₀} → GroupEquiv ((A ⊕ B) ⊕ C) (A ⊕ B ⊕ C)
fst associate = isoToEquiv (iso (λ { ((x , y) , z) → x , y , z })
  (λ { (x , y , z) → (x , y) , z }) (λ _ → refl) (λ _ → refl))
snd associate = makeIsGroupHom (λ _ _ → refl)

module At {K L G : Group₀} (r : ℕ) (c : Comm G) (small : Killed (2 ^ r) K)
  (odd : (k : ℕ) (y : fst L) → dyadic L k y ≡ GroupStr.1g (snd L) → y ≡ GroupStr.1g (snd L))
  (e : GroupEquiv (K ⊕ L) G) where
  module A = Torsion G c (2 ^ r)
  private
    module R = ReadPrimary.Along K L G e r (λ x → doubles K r x ∙ small x) odd idGroupEquiv

    include : GroupHom K A.group
    fst include x = fst R.put x , send {n = 2 ^ r} R.put x (small x)
    snd include = makeIsGroupHom (λ x y → kerGroup≡ A.scale (IsGroupHom.pres· (snd R.put) x y))

    abstract
      injective : isInjective include
      injective x t = sym (cong fst (retEq (fst e) (x , GroupStr.1g (snd L))))
        ∙ cong (fst R.binary) (cong fst t) ∙ IsGroupHom.pres1 (snd R.binary)

      onto : isSurjective include
      onto (v , t) = T.∣ fst R.binary v , kerGroup≡ A.scale
        (R.read v T.∣ r , doubles G r v ∙ t ∣₁) ∣₁

  chart : GroupEquiv K A.group
  chart = BijectionIsoToGroupEquiv (bijIso include injective onto)

  abstract
    reduce : (k : ℕ) (x : fst G) → Period (2 ^ k) G x → Period (2 ^ r) G x
    reduce k x t = sym (doubles G r x) ∙ R.detects x (R.vanishes x T.∣ k , doubles G k x ∙ t ∣₁)
