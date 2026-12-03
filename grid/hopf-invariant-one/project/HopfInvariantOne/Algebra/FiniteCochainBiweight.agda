{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainBiweight where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ; isProp×)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as H

module Fixed (G : AbGroup ℓ-zero) (p w : AbGroupHom G G) where
  module A = AbGroupStr (G .snd)
  Closed : G .fst → Type₀
  Closed x = (p .fst x ≡ x) × (w .fst x ≡ x)
  Coeff = Σ[ x ∈ G .fst ] Closed x
  prop : ∀ x → isProp (Closed x)
  prop x = isProp× (A.is-set _ _) (A.is-set _ _)
  same : ∀ {u v : Coeff} → u .fst ≡ v .fst → u ≡ v
  same = Σ≡Prop prop
  group : AbGroup ℓ-zero
  group = makeAbGroup {G = Coeff}
    (A.0g , IsGroupHom.pres1 (p .snd) , IsGroupHom.pres1 (w .snd))
    (λ x y → (x .fst A.+ y .fst) , (IsGroupHom.pres· (p .snd) _ _ ∙ cong₂ A._+_ (x .snd .fst) (y .snd .fst))
      , (IsGroupHom.pres· (w .snd) _ _ ∙ cong₂ A._+_ (x .snd .snd) (y .snd .snd)))
    (λ x → A.- x .fst , (IsGroupHom.presinv (p .snd) _ ∙ cong A.-_ (x .snd .fst))
      , (IsGroupHom.presinv (w .snd) _ ∙ cong A.-_ (x .snd .snd)))
    (isSetΣ A.is-set (λ x → isProp→isSet (prop x))) (λ x y z → same (A.+Assoc _ _ _))
    (λ x → same (A.+IdR _)) (λ x → same (A.+InvR _)) (λ x y → same (A.+Comm _ _))

module Map {G K : AbGroup ℓ-zero} (p w : AbGroupHom G G) (q z : AbGroupHom K K) (f : AbGroupHom G K)
  (first : ∀ x → q .fst (f .fst x) ≡ f .fst (p .fst x)) (second : ∀ x → z .fst (f .fst x) ≡ f .fst (w .fst x)) where
  module S = Fixed G p w
  module T = Fixed K q z
  map : AbGroupHom S.group T.group
  map .fst x = f .fst (x .fst) , (first (x .fst) ∙ cong (f .fst) (x .snd .fst)) , (second (x .fst) ∙ cong (f .fst) (x .snd .snd))
  map .snd = makeIsGroupHom (λ x y → T.same (IsGroupHom.pres· (f .snd) _ _))

Select = ℕ → Bool
up down : Select → Select
up s zero = false
up s (suc i) = s i
down s i = s (suc i)
module Complex (G : AbGroup ℓ-zero) (p : Select → AbGroupHom G G) (w d : AbGroupHom G G)
  (p-law : ∀ s x → p s .fst (d .fst x) ≡ d .fst (p (down s) .fst x))
  (w-law : ∀ x → w .fst (d .fst x) ≡ d .fst (w .fst x))
  (square : ∀ x → d .fst (d .fst x) ≡ AbGroupStr.0g (G .snd)) (s : Select) where
  module I = Fixed G (p (down s)) w
  module M = Fixed G (p s) w
  module O = Fixed G (p (up s)) w
  complex : H.ShortComplex ℓ-zero
  complex .H.ShortComplex.Incoming = I.group
  complex .H.ShortComplex.Middle = M.group
  complex .H.ShortComplex.Outgoing = O.group
  complex .H.ShortComplex.incoming = Map.map {G = G} {K = G} (p (down s)) w (p s) w d (p-law s) w-law
  complex .H.ShortComplex.outgoing = Map.map {G = G} {K = G} (p s) w (p (up s)) w d (p-law (up s)) w-law
  complex .H.ShortComplex.square-zero x = O.same (square (x .fst))
