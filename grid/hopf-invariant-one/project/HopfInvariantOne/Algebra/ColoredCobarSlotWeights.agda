{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarSlotWeights where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (discreteℕ; isSetℕ)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as V
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
import HopfInvariantOne.Algebra.ColoredCobarIndexedFaces as Faces

module At (A : Type₀) (weight : A → ℕ) (G : AbGroup ℓ-zero) (t : ℕ) where
  open AbGroupStr (G .snd) using (0g; +IdL) renaming (_+_ to _⊕_)
  weight-of : ∀ {k} → V.Vec (Slot A) k → ℕ
  weight-of V.[] = zero
  weight-of (unit V.∷ us) = weight-of us
  weight-of (pos a V.∷ us) = weight a + weight-of us

  Index : ℕ → Type₀
  Index k = Σ[ us ∈ V.Vec (Slot A) k ] weight-of us ≡ t
  Coeff Full : ℕ → AbGroup ℓ-zero
  Coeff k = ΠAbGroup {X = Index k} (λ _ → G)
  Full k = ΠAbGroup {X = V.Vec (Slot A) k} (λ _ → G)
  extend : ∀ {k} → Coeff k .fst → Full k .fst
  extend f us with discreteℕ (weight-of us) t
  ... | yes p = f (us , p)
  ... | no _ = 0g
  extends : ∀ {k} (f : Coeff k .fst) (w : Index k) → extend f (w .fst) ≡ f w
  extends f (us , p) with discreteℕ (weight-of us) t
  ... | yes q = cong (λ r → f (us , r)) (isSetℕ _ _ q p)
  ... | no ne = Empty.rec (ne p)
  private
    add : ∀ {k} (f g : Coeff k .fst) us → extend (λ w → f w ⊕ g w) us ≡ extend f us ⊕ extend g us
    add f g us with discreteℕ (weight-of us) t
    ... | yes _ = refl
    ... | no _ = sym (+IdL 0g)
  extension : ∀ k → AbGroupHom (Coeff k) (Full k)
  extension k .fst = extend
  extension k .snd = makeIsGroupHom (λ f g → funExt (add f g))

  Rows : ℕ → ℕ → AbGroup ℓ-zero
  Rows m k = ΠAbGroup {X = Subset m (suc k)} (λ _ → Coeff k)
  on-rows : ∀ {m k} {H : AbGroup ℓ-zero} → AbGroupEquiv H (Coeff k)
    → AbGroupEquiv (ΠAbGroup {X = Subset m (suc k)} (λ _ → H)) (Rows m k)
  on-rows e .fst = isoToEquiv (iso (λ f p → e .fst .fst (f p)) (λ g p → invEq (e .fst) (g p))
    (λ g → funExt (λ p → secEq (e .fst) (g p))) (λ f → funExt (λ p → retEq (e .fst) (f p))))
  on-rows e .snd = makeIsGroupHom (λ f g → funExt (λ p → IsGroupHom.pres· (e .snd) (f p) (g p)))
