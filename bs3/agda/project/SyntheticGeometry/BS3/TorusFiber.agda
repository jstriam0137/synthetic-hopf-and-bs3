{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.TorusFiber where

-- Transport in a contractible total family identifies the actual fiber of
-- an inclusion.  The sphere coordinate is recovered from that same fiber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fib
import Cubical.HITs.Truncation as Tr

private
  variable ℓA ℓB ℓP : Level

module Family {B : Type ℓB} (P : B → Type ℓP) (b₀ : B) (p₀ : P b₀)
  (contract : isContr (Σ B P)) where
  transport-map : (b : B) → (b₀ ≡ b) → P b
  transport-map b p = subst P p p₀
  transport-fiber : (b : B) (y : P b)
    → fiber (transport-map b) y ≃ Path (Σ B P) (b₀ , p₀) (b , y)
  transport-fiber b y = ΣPathTransport≃PathΣ (b₀ , p₀) (b , y)
  transport-equiv : (b : B) → (b₀ ≡ b) ≃ P b
  transport-equiv b .fst = transport-map b
  transport-equiv b .snd .equiv-proof y = isOfHLevelRespectEquiv 0
    (invEquiv (transport-fiber b y)) (isContr→isContrPath contract (b₀ , p₀) (b , y))

  reverse-path : (b : B) → (b ≡ b₀) ≃ (b₀ ≡ b)
  reverse-path b = isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))

  restriction : {A : Type ℓA} (j : A → B) → fiber j b₀ ≃ (Σ[ a ∈ A ] P (j a))
  restriction j = Σ-cong-equiv-snd λ a → compEquiv (reverse-path (j a)) (transport-equiv (j a))

  restriction-coordinate : {A : Type ℓA} (j : A → B) (z : fiber j b₀)
    → fst (restriction j .fst z) ≡ fst z
  restriction-coordinate j z = refl

module CoverInclusion (A : Pointed ℓA) (B : Pointed ℓB) (P : typ B → Type ℓP)
  (contract : isContr (Σ (typ B) P)) (p₀ : P (pt B))
  (j : Tr.∥ typ A ∥ 4 → typ B) (point : j Tr.∣ pt A ∣ ≡ pt B)
  (charts : (b : Tr.∥ typ A ∥ 4) → P (j b) ≃ fiber (Tr.∣_∣ₕ {n = 4}) b)
  (point-chart : charts Tr.∣ pt A ∣ .fst (subst P (sym point) p₀) ≡ (pt A , refl)) where
  module Transport = Family P (pt B) p₀ contract using (restriction)

  to-cover : fiber j (pt B) → Σ[ b ∈ Tr.∥ typ A ∥ 4 ] fiber (Tr.∣_∣ₕ {n = 4}) b
  to-cover z = fst z , charts (fst z) .fst (snd (Transport.restriction j .fst z))

  equivalence : fiber j (pt B) ≃ typ A
  equivalence = compEquiv (Transport.restriction j)
    (compEquiv (Σ-cong-equiv-snd charts) (invEquiv (Fib.totalEquiv (Tr.∣_∣ₕ {n = 4}))))

  sphere-coordinate : (z : fiber j (pt B)) → Tr.∣ equivalence .fst z ∣ ≡ fst z
  sphere-coordinate z = snd (snd (to-cover z))

  pointed-equivalence : (fiber j (pt B) , (Tr.∣ pt A ∣ , point)) ≃∙ A
  pointed-equivalence = equivalence , cong fst point-chart
