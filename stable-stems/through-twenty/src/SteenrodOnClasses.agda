{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodOnClasses where

-- An element of the free degree-r group acts on any cohomology class.
-- The output is read in the requested homogeneous piece. This avoids
-- commuting transports in calculations with several suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; +-zero)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; degree)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
open import AdamsTerms using (H; module At)
open import AdmissiblePairs
import SteenrodRightOne as Words
open IsGroupHom

private
  variable
    n r d : ℕ
    X : Pointed₀

first : {X : Pointed₀} (n : ℕ) → AbGroupHom (H X n) (H X (suc n))
first {X} n = compGroupHom (At.R.embed X n)
  (compGroupHom (At.T.Sq X 1) (At.project X n))

abstract
  first-word : (x : fst (H X n)) →
    fst (At.R.embed X (suc n)) (fst (first {X} n) x) ≡ fst (At.T.Sq X 1) (fst (At.R.embed X n) x)
  first-word {X = X} {n = n} x =
    At.evaluate X n n (1 ∷ []) x (+-suc n 0 ∙ cong suc (+-zero n))

  first-first : (x : fst (H X n)) → fst (first {X} (suc n)) (fst (first {X} n) x)
    ≡ AbGroupStr.0g (snd (H X (suc (suc n))))
  first-first {X = X} {n = n} x = A.R.faithful (suc (suc n)) _ _
    (first-word {X = X} {n = suc n} (fst (first {X} n) x)
      ∙ cong (fst (A.T.Sq 1)) (first-word {X = X} {n = n} x)
      ∙ sym (G.+IdR _) ∙ C.cancels 2 ((1 ∷ 1 ∷ []) ∷ []) refl
      ∙ sym (pres1 (snd (A.R.embed (suc (suc n))))))
    where
    module A = At X
    module G = AbGroupStr (snd A.V)
    module C = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed n) x)

module AtClass (X : Pointed₀) (n : ℕ) (x : fst (H X n)) where
  private module U = At X using (module R; evaluate; project; red-two)
  word : (r d : ℕ) → BasisWord r → fst (H X (suc d))
  word r d w = fst (U.project d) (U.R.Words.evaluate (fst w) (fst (U.R.embed n) x))

  act : (r d : ℕ) → AbGroupHom (Words.V r) (H X (suc d))
  act r d = fst (Words.Chart.extend r (H X (suc d)) (U.red-two (suc d)) (word r d))

  abstract
    on-basis : (r d : ℕ) (w : BasisWord r) → fst (act r d) (Words.unit w) ≡ word r d w
    on-basis r d w = snd (Words.Chart.extend r (H X (suc d)) (U.red-two (suc d)) (word r d)) w

    embedded : (r d : ℕ) → n + r ≡ suc d → (w : BasisWord r) →
      fst (U.R.embed (suc d)) (word r d w) ≡ U.R.Words.evaluate (fst w) (fst (U.R.embed n) x)
    embedded r d p w = U.evaluate d n (fst w) x
      (Stable.output-degree n (fst w) ∙ cong (n +_) (snd (snd w)) ∙ p)

module Append (X : Pointed₀) (n : ℕ) (x : fst (H X n)) where
  private
    module A = At X
    module E = AtClass X n x using (act; on-basis)
    y = fst (first {X} n) x
    module F = AtClass X (suc n) y using (act; on-basis; word)

    terminal : (w : Word) (q : Closed w) →
      A.R.Words.evaluate w (fst (A.R.embed (suc n)) y) ≡ AbGroupStr.0g (snd A.V)
    terminal w (v , p) =
      cong (λ z → A.R.Words.evaluate z (fst (A.R.embed (suc n)) y)) (sym p)
      ∙ A.A.concatenation v (1 ∷ []) (fst (A.R.embed (suc n)) y)
      ∙ cong (A.R.Words.evaluate v)
        (sym (first-word {X = X} {n = suc n} y)
          ∙ cong (fst (A.R.embed (suc (suc n)))) (first-first {X = X} {n = n} x)
          ∙ pres1 (snd (A.R.embed (suc (suc n)))))
      ∙ A.A.unit v

    act-one : (r d : ℕ) (u : BasisWord r) (z : Open (fst u) ⊎ Closed (fst u)) →
      fst (E.act (suc r) d) (Words.branch u z) ≡ F.word r d u
    act-one r d u (inl p) = E.on-basis (suc r) d (letter u p)
      ∙ cong (fst (A.project d))
        (A.A.concatenation (fst u) (1 ∷ []) (fst (A.R.embed n) x)
          ∙ cong (A.R.Words.evaluate (fst u)) (sym (first-word {X = X} {n = n} x)))
    act-one r d u (inr p) = pres1 (snd (E.act (suc r) d))
      ∙ sym (cong (fst (A.project d)) (terminal (fst u) p) ∙ pres1 (snd (A.project d)))

  abstract
    right : (r d : ℕ) (v : fst (Words.V r)) →
      fst (E.act (suc r) d) (fst (Words.right r) v) ≡ fst (F.act r d) v
    right r d = Words.agreement {r = r} {W = H X (suc d)}
      (compGroupHom (Words.right r) (E.act (suc r) d)) (F.act r d)
      (λ t → cong (fst (E.act (suc r) d)) (Words.on-unit t)
        ∙ act-one r d t (Words.typeOf t) ∙ sym (F.on-basis r d t))
