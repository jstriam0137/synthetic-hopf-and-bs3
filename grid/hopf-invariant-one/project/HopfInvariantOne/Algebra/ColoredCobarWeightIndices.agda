{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarWeightIndices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Cubical.Data.Nat.Properties using (≡ᵇ→≡; ≡→≡ᵇ; isSetℕ)
open import Cubical.Data.Bool using (Bool; false; true; Bool→Type; isSetBool; false≢true)
open import Cubical.Data.Unit.Base using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
import HopfInvariantOne.Algebra.ColoredCobarWordCoordinates as W
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Weight
import HopfInvariantOne.Algebra.FiniteCochainSupportedFunctions as Support

private
  holds : ∀ {b} → b ≡ true → Bool→Type b
  holds {true} e = tt
  holds {false} e = Empty.rec (false≢true e)
  path : ∀ {b} → Bool→Type b → b ≡ true
  path {true} h = refl
  path {false} ()
eq-nat : ∀ {r k} → (r ≡ᵇ k) ≡ true → r ≡ k
eq-nat {r} {k} e = ≡ᵇ→≡ {r} {k} (holds e)
nat-eq : ∀ {r k} → r ≡ k → (r ≡ᵇ k) ≡ true
nat-eq {r} {k} e = path (≡→≡ᵇ {r} {k} e)

module At (A : Type₀) (weight : A → ℕ) (G : AbGroup ℓ-zero) (m k t : ℕ)
  (d : ℕ → Bool) (exact : ∀ r → d (suc r) ≡ (r ≡ᵇ k)) where
  module T = Weight.At A weight G t
  module S = Support.At (W.At.ColoredWord A m) G (λ z → d (suc (z .fst))) (λ z → T.weight-of (z .snd .snd) ≡ᵇ t)
  Pair : ℕ → Type₀
  Pair r = Subset m (suc r) × T.Index r
  private
    Pairs = Σ[ r ∈ ℕ ] (r ≡ k) × Pair r
    to : S.Index → Pairs
    to ((r , p , us) , e , w) = r , eq-nat (sym (exact r) ∙ e) , p , us , eq-nat w
    back : Pairs → S.Index
    back (r , e , p , us , w) = (r , p , us) , (exact r ∙ nat-eq e) , nat-eq w
    iso₁ : Iso S.Index Pairs
    Iso.fun iso₁ = to
    Iso.inv iso₁ = back
    Iso.sec iso₁ (r , e , p , us , w) = cong (r ,_) (ΣPathP (isSetℕ _ _ _ e , cong (p ,_) (Σ≡Prop (λ _ → isSetℕ _ _) refl)))
    Iso.ret iso₁ ((r , p , us) , e , w) = Σ≡Prop (λ _ → isProp× (isSetBool _ _) (isSetBool _ _)) refl
    iso₂ : Iso Pairs (Pair k)
    Iso.fun iso₂ (r , e , z) = subst Pair e z
    Iso.inv iso₂ z = k , refl , z
    Iso.sec iso₂ z = substRefl {B = Pair} z
    Iso.ret iso₂ (r , e , z) i = e (~ i) , (λ j → e (~ i ∨ j)) , subst-filler Pair e z (~ i)
  index : Iso S.Index (Pair k)
  index = compIso iso₁ iso₂
  reindex : AbGroupEquiv S.Term (T.Rows m k)
  reindex .fst = isoToEquiv (iso (λ f p u → f (Iso.inv index (p , u))) (λ g a → g (Iso.fun index a .fst) (Iso.fun index a .snd))
    (λ g → funExt (λ p → funExt (λ u → cong (λ z → g (z .fst) (z .snd)) (Iso.sec index (p , u)))))
    (λ f → funExt (λ a → cong f (Iso.ret index a))))
  reindex .snd = makeIsGroupHom (λ _ _ → refl)
