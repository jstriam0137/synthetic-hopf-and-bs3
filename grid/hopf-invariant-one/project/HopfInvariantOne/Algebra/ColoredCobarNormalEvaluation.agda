{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarNormalEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; invGroupEquiv)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
open import HopfInvariantOne.Algebra.ColoredCobarBundledRows using (In)
import HopfInvariantOne.Algebra.ColoredCobarNormalWindow as N
import HopfInvariantOne.Algebra.FiniteCochainWeightFunctionals as W

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m k : ℕ) (d w : ℕ → Bool)
  (exact : ∀ r → d (suc r) ≡ (r ≡ᵇ k)) (room : In zero m k) where
  module B = N.At A weight combine preserves V twice m k d w exact
  module R = B.Room (λ _ → room)
  module F = W.At (Vec.Vec A k) V (λ ts → w (B.K.W.W.wt ts))
  module With (p : AbGroupHom F.G F.G) (law : ∀ u ts → p .fst u ts ≡ F.gate (w (B.K.W.W.wt ts)) (u ts)) where
    module U = F.With p law
    private
      same : ∀ b x → F.gate b x ≡ B.S.gate b x
      same false x = refl
      same true x = refl
      value : B.Fixed.Coeff → U.F.Point
      value v = B.R.at (v .fst) room , funExt (λ ts → law (B.R.at (v .fst) room) ts ∙ same _ _ ∙ sym (B.reads-weight (v .fst) room ts)
        ∙ cong (λ c → B.R.at c room ts) (v .snd .snd))
      composed = compGroupEquiv R.row (invGroupEquiv U.equivalence)
      agrees : ∀ v → composed .fst .fst v ≡ value v
      agrees v = retEq (U.equivalence .fst) (value v)
    evaluation : AbGroupEquiv B.Fixed.group U.F.group
    evaluation .fst .fst = value
    evaluation .fst .snd = subst isEquiv (funExt agrees) (composed .fst .snd)
    evaluation .snd = makeIsGroupHom (λ u v → U.F.same (funExt (λ ts →
      funExt⁻ (IsGroupHom.pres· (B.R.rows .snd) (u .fst) (v .fst)) (k , room , ts))))
