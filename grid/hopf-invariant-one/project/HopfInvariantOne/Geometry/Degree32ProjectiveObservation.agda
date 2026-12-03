{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveObservation where

-- Turn projective coefficient functionals on the actual group into
-- injectivity on its 4096 specified sums of the twelve named operations.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_; if_then_else_)
open import Cubical.Data.Bool.Properties using (⊕-identityʳ)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.SumFin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (indicator; entry; recover)
open import HopfInvariantOne.Algebra.Degree32ProjectiveLinearRead using (parity; recovers; values)
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as C
open import HopfInvariantOne.Geometry.Degree32FiniteBound using (evaluation; words; selected; from-bound)

private
  contribution : Bool → Bool → Bool → Bool
  contribution false bit tail = tail
  contribution true bit tail = bit ⊕ tail

  table : Index → (ws : List Index) → (Fin (length ws) → Bool) → Bool
  table a [] f = false
  table a (w ∷ ws) f = contribution (indicator a w) (f fzero) (table a ws (λ k → f (fsuc k)))

  step : (a : Index) (w : Index) (ws : List Index) (bit : Bool) → (tail : List Index) → (v : Bool) →
    parity a tail ≡ v → parity a (if bit then w ∷ tail else tail) ≡ contribution (indicator a w) bit v
  step a w ws false tail v e with indicator a w
  ... | true = e
  ... | false = e
  step a w ws true tail v e with indicator a w
  ... | true = cong (true ⊕_) e
  ... | false = e

  selected-parity : (a : Index) (ws : List Index) (f : Fin (length ws) → Bool) →
    parity a (selected ws f) ≡ table a ws f
  selected-parity a [] f = refl
  selected-parity a (w ∷ ws) f with f fzero
  ... | false = step a w ws false _ _ (selected-parity a ws (λ k → f (fsuc k)))
  ... | true = step a w ws true _ _ (selected-parity a ws (λ k → f (fsuc k)))

  wordAt : Fin 12 → Index
  wordAt fzero = w9-4-2-1
  wordAt (fsuc fzero) = w10-4-2
  wordAt (fsuc (fsuc fzero)) = w10-5-1
  wordAt (fsuc (fsuc (fsuc fzero))) = w11-4-1
  wordAt (fsuc (fsuc (fsuc (fsuc fzero)))) = w11-5
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = w12-3-1
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = w12-4
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = w13-2-1
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = w13-3
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = w14-2
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = w15-1
  wordAt (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = w16

  lookup-bit : (k : Fin 12) (f : Fin 12 → Bool) → table (wordAt k) words f ≡ f k
  lookup-bit fzero f = ⊕-identityʳ _
  lookup-bit (fsuc fzero) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc fzero)) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc fzero))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc fzero)))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) f = ⊕-identityʳ _
  lookup-bit (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) f = ⊕-identityʳ _

module From (read : Index → AbGroupHom C.G Scalars)
  (on-word : (r w : Index) → read r .fst (C.Low.value w) ≡ entry r w) where
  private
    linear : (r : Index) (ws : List Index) → read r .fst (C.Low.read ws) ≡ values ws r
    linear r [] = IsGroupHom.pres1 (read r .snd)
    linear r (w ∷ ws) = IsGroupHom.pres· (read r .snd) (C.Low.value w) (C.Low.read ws)
      ∙ cong₂ _⊕_ (on-word r w) (linear r ws)
    reads-bit : (k : Fin 12) (f : Fin 12 → Bool) →
      recover (wordAt k) (λ r → read r .fst (evaluation f)) ≡ f k
    reads-bit k f = cong (recover (wordAt k)) (funExt λ r → linear r (selected words f))
      ∙ recovers (wordAt k) (selected words f) ∙ selected-parity (wordAt k) words f ∙ lookup-bit k f

  independent : (x y : Fin 12 → Bool) → evaluation x ≡ evaluation y → x ≡ y
  independent x y e = funExt λ k → sym (reads-bit k x)
    ∙ cong (λ z → recover (wordAt k) (λ r → read r .fst z)) e ∙ reads-bit k y

  spans : (finite : isFinSet (C.G .fst)) → card (_ , finite) ≤ 4096 → C.Low.Covers
  spans finite bound = from-bound finite bound independent
