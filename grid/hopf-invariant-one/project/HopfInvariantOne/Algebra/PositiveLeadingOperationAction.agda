{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.PositiveLeadingOperationAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
import HopfInvariantOne.Algebra.FreeLeadingBarContraction as Leading

module At (S₀ T₀ : ℕ → AbGroup ℓ-zero)
  (sd : (s : ℕ) → AbGroupHom (S₀ (suc s)) (S₀ s))
  (td : (s : ℕ) → AbGroupHom (T₀ (suc s)) (T₀ s))
  (s0 : ∀ z → sd 0 .fst z ≡ AbGroupStr.0g (S₀ 0 .snd))
  (t0 : ∀ z → td 0 .fst z ≡ AbGroupStr.0g (T₀ 0 .snd))
  (twoS : ∀ s z → AbGroupStr._+_ (S₀ s .snd) z z ≡ AbGroupStr.0g (S₀ s .snd))
  (twoT : ∀ s z → AbGroupStr._+_ (T₀ s .snd) z z ≡ AbGroupStr.0g (T₀ s .snd))
  (squareS : ∀ s z → sd s .fst (sd (suc s) .fst z) ≡ AbGroupStr.0g (S₀ s .snd))
  (squareT : ∀ s z → td s .fst (td (suc s) .fst z) ≡ AbGroupStr.0g (T₀ s .snd))
  (prefix : (s : ℕ) → AbGroupHom (S₀ s) (T₀ (suc s)))
  (merge : (s : ℕ) → AbGroupHom (S₀ (suc s)) (T₀ (suc s)))
  (decompose : ∀ s z → td (suc s) .fst (prefix (suc s) .fst z) ≡
    AbGroupStr._+_ (T₀ (suc s) .snd) (merge s .fst z) (prefix s .fst (sd s .fst z))) where
  private
    module S where
      B = S₀
      boundary = sd
      open Leading.At S₀ sd s0 twoS squareS public using (unit-leading; positive-leading) renaming (F to free-leading; d to differential)
    module T where
      B = T₀
      boundary = td
      open Leading.At T₀ td t0 twoT squareT public using (positive-leading; augmentation; on-positive) renaming (F to free-leading; d to differential)
    module G (s : ℕ) = AbGroupStr (T₀ s .snd)
    same : (s : ℕ) (x y : T₀ s .fst) → G._+_ s x y ≡ G.0g s → x ≡ y
    same s x y q = sym (G.+IdR s x) ∙ cong (G._+_ s x) (sym (twoT s y)) ∙ G.+Assoc s x y y ∙ cong (λ z → G._+_ s z y) q ∙ G.+IdL s y
  merge-boundary : (s : ℕ) (y : S.B (suc (suc s)) .fst) →
    T.boundary (suc s) .fst (merge (suc s) .fst y) ≡ merge s .fst (S.boundary (suc s) .fst y)
  merge-boundary s y = same (suc s) _ _ (sym expand ∙ squareT (suc s) (prefix (suc (suc s)) .fst y))
    where
    d : AbGroupHom (T₀ (suc (suc s))) (T₀ (suc s))
    d = T.boundary (suc s)
    z : S₀ (suc s) .fst
    z = S.boundary (suc s) .fst y
    expand : d .fst (T.boundary (suc (suc s)) .fst (prefix (suc (suc s)) .fst y)) ≡
      G._+_ (suc s) (d .fst (merge (suc s) .fst y)) (merge s .fst z)
    expand = cong (d .fst) (decompose (suc s) y)
      ∙ IsGroupHom.pres· (d .snd) (merge (suc s) .fst y) (prefix (suc s) .fst z)
      ∙ cong (G._+_ (suc s) (d .fst (merge (suc s) .fst y))) (decompose s z
        ∙ cong (G._+_ (suc s) (merge s .fst z)) (cong (prefix s .fst) (squareS s y) ∙ IsGroupHom.pres1 (prefix s .snd))
        ∙ G.+IdR (suc s) _)

  private
    fst-map : (s : ℕ) → AbGroupHom (S.free-leading s) (S.B s)
    fst-map s = fst , makeIsGroupHom λ _ _ → refl
    snd-map : (s : ℕ) → AbGroupHom (S.free-leading s) (S.B (suc s))
    snd-map s = snd , makeIsGroupHom λ _ _ → refl
    body : (s : ℕ) → AbGroupHom (S.free-leading s) (T.B (suc s))
    body s = addGroupHom (S.free-leading s) (T.B (suc s))
      (compGroupHom (fst-map s) (prefix s))
      (compGroupHom (snd-map s) (merge s))
  action : (s : ℕ) → AbGroupHom (S.free-leading s) (T.free-leading s)
  action s = compGroupHom (body s) (T.positive-leading s)
  on-unit : (s : ℕ) (x : S.B s .fst) → action s .fst (S.unit-leading s .fst x) ≡ T.positive-leading s .fst (prefix s .fst x)
  on-unit s x = cong (T.positive-leading s .fst) (cong (G._+_ (suc s) (prefix s .fst x)) (IsGroupHom.pres1 (merge s .snd)) ∙ G.+IdR (suc s) _)
  on-positive : (s : ℕ) (y : S.B (suc s) .fst) → action s .fst (S.positive-leading s .fst y) ≡ T.positive-leading s .fst (merge s .fst y)
  on-positive s y = cong (T.positive-leading s .fst) (cong (λ z → G._+_ (suc s) z (merge s .fst y)) (IsGroupHom.pres1 (prefix s .snd)) ∙ G.+IdL (suc s) _)
  augmented : (x : S.free-leading 0 .fst) → T.augmentation .fst (action 0 .fst x) ≡ G.0g 0
  augmented x = refl

  chain : (s : ℕ) (x : S.free-leading (suc s) .fst) → T.differential s .fst (action (suc s) .fst x) ≡ action s .fst (S.differential s .fst x)
  chain s (x , y) = T.on-positive s (body (suc s) .fst (x , y)) ∙ cong (T.positive-leading s .fst)
    (IsGroupHom.pres· (T.boundary (suc s) .snd) (prefix (suc s) .fst x) (merge (suc s) .fst y)
    ∙ cong₂ H._+_ (decompose s x) (merge-boundary s y)
    ∙ cong (λ u → u H.+ v) (H.+Comm (merge s .fst x) (prefix s .fst (S.boundary s .fst x)))
    ∙ sym (H.+Assoc (prefix s .fst (S.boundary s .fst x)) (merge s .fst x) v)
    ∙ cong (H._+_ (prefix s .fst (S.boundary s .fst x))) (sym (IsGroupHom.pres· (merge s .snd) x (S.boundary (suc s) .fst y))))
    where
    module H = G (suc s)
    v : T₀ (suc s) .fst
    v = merge s .fst (S.boundary (suc s) .fst y)
