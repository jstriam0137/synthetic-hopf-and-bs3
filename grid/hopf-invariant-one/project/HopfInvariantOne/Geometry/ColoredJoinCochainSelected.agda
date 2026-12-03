{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochainSelected where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
open import HopfInvariantOne.Geometry.ColoredJoinCochain
import HopfInvariantOne.Geometry.CofiberCounit as C

trace : (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) (z : parameter ps s u)
  (b : boundary (pair s)) → pt Z ≡ value (coordinate ps s u Z φ) (cell ps s u z (into (pair s) b))
trace ps zero u Z φ z ()
trace (P ∷ ps) (suc s) (S.inl u) Z φ z b = trace ps (suc s) u Z φ z b
trace (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inl d) = refl
trace (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (inl b)) = refl
trace (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (inr tt)) = refl
trace (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (push b k)) j = trace ps s u (Ω Z) (λ z → φ (z , p)) z b j k
trace (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (push b k) = refl

private
  literal : (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) (z : parameter ps s u)
    (b : boundary (pair s)) → PathP (λ i → pt Z ≡ disk-value ps s u Z φ z (into (pair s) b) i)
      (trace ps s u Z φ z b) (track s Z (φ z) b)
  literal ps zero u Z φ z ()
  literal (P ∷ ps) (suc s) (S.inl u) Z φ z b = literal ps (suc s) u Z φ z b
  literal (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inl h) = refl
  literal (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (inl b)) = refl
  literal (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (inr tt)) = refl
  literal (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (push b k)) i j = literal ps s u (Ω Z) (λ z → φ (z , p)) z b i j k
  literal (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (push b k) = refl

  compatible : (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) (z : parameter ps s u)
    (b : boundary (pair s)) → PathP (λ i → pt Z ≡ value (coordinate ps s u Z φ) (square (attachment ps s (u , z)) b i))
      (trace ps s u Z φ z b) (null (coordinate ps s u Z φ) (attach (attachment ps s (u , z)) b))
  compatible ps zero u Z φ z ()
  compatible (P ∷ ps) (suc s) (S.inl u) Z φ z b = compatible ps (suc s) u Z φ z b
  compatible (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inl h) = refl
  compatible (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (inl b)) = refl
  compatible (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (inr tt)) = refl
  compatible (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr (push b k)) i j = compatible ps s u (Ω Z) (λ z → φ (z , p)) z b i j k
  compatible (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (push b k) = refl

module At (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) (z : parameter ps s u) where
  q = coordinate ps s u Z φ
  a = attachment ps s (u , z)
  f = into (pair s)
  g = step (skeleton ps) s
  canonical = C.cofiber-map∙ f g (attach a) (cell ps s u z) (square a)
  component : C.cofiber-extension∙ g (pt Z) (value q) (null q) ∘∙ canonical ≡ on-sphere s Z (φ z)
  component = C.extension-after-cofiber-map∙ f g (attach a) (cell ps s u z) (square a) (pt Z) (value q) (null q)
    ∙ cong (C.cofiber-extension∙ f (pt Z) (λ h → value q (cell ps s u z h))) (funExt repair)
    ∙ (λ i → C.cofiber-extension∙ f (pt Z) (λ d → disk-value ps s u Z φ z d i) (λ b → literal ps s u Z φ z b i))
    where
    repair : (b : boundary (pair s)) → null q (attach a b) ∙ cong (value q) (sym (square a b)) ≡ trace ps s u Z φ z b
    repair b = (λ i → compatible ps s u Z φ z b (~ i) ∙ (λ j → value q (square a b ((~ i) ∧ ~ j))))
      ∙ sym (rUnit (trace ps s u Z φ z b))
