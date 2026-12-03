{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StablePrimitiveWordDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ; injSuc; predℕ; znots; snotz)
open import Cubical.Data.Nat.Order using (_≤_; _<_; <-irrefl; <-+ˡ; <≤-trans; ≤SumLeft; ¬-<-zero)
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation using (module DegreeTransport)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as R
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Algebra.BinaryBasisHomEquality as Equality
import HopfInvariantOne.Algebra.AdmissibleWords as W

module At (k q : ℕ) (pos : 0 < q) (window : q < 2 + k) where
  n = 2 + k
  N = k + q
  K = EM∙ ℤ/2 n
  private
    module S = Stable.At (suc k) q window using (Word; reduced; word; reduced-word)
    module I = Sphere.Initial (suc k) using (fundamental; other-degree)
    module A = Primitive.On I.fundamental N using (Forms; tests; Tests)
    module L = R.At K using (reduced-word)
    fund : coHomRed n ℤ/2 K
    fund = ST.∣ idfun∙ K ∣₂
    red : ℕ → Type₀
    red d = coHomRed d ℤ/2 K
    change : ∀ {l m : ℕ} (p : l ≡ m) (x : red l) → reduced-degree-map {A = K} p x ≡ subst red p x
    change {l} = J (λ m p → (x : red l) → reduced-degree-map {A = K} p x ≡ subst red p x)
      (λ x → DegreeTransport.degree-refl {X = K} x ∙ sym (transportRefl x))
    above : (a : ℕ) (w : W.Word) → 0 < a → n < R.output n (a ∷ w)
    above a w positive = subst (n <_) (sym (Word.output-degree n (a ∷ w))) (subst (_< n + W.degree (a ∷ w)) (+-zero n)
      (<-+ˡ {k = n} (<≤-trans positive ≤SumLeft)))
  Forms = A.Forms
  read : AbGroupHom Forms ℤ/2
  read .fst f = f .fst .fst (SqRed⁺ n q fund)
  read .snd = makeIsGroupHom λ _ _ → refl
  module Compare (f g : Forms .fst) (same : read .fst f ≡ read .fst g) where
    private
      Eq : red (2 + N) → Type₀
      Eq x = f .fst .fst x ≡ g .fst .fst x
      composite : (l i : ℕ) (h : n < l) (p : l + suc i ≡ 2 + N) (x : red l) → Eq (subst red p (SqRed⁺ l (suc i) x))
      composite zero i h p x = Empty.rec (¬-<-zero h)
      composite (suc l) i h p x = subst Eq (cong (λ e → reduced-degree-map e (SqRed⁺ (suc l) (suc i) x))
        (isSetℕ _ _ (cong suc (injSuc p)) p) ∙ change p _) (funExt⁻ (f .snd) test ∙ sym (funExt⁻ (g .snd) test))
        where
        test : A.Tests
        test = l , i , injSuc p , x , I.other-degree l (λ e → <-irrefl (subst (n <_) e h)) _
      singleton : (a : ℕ) (p : a + 0 ≡ q) → Eq (Word.At.Data.word K n (a ∷ []) fund q p)
      singleton a p = subst Eq (sym path) same
        where
        j : a ≡ q
        j = sym (+-zero a) ∙ p
        align : ∀ {a b : ℕ} (j : a ≡ b) → subst red (cong (n +_) j) (SqRed⁺ n a fund) ≡ SqRed⁺ n b fund
        align {a} = J (λ b j → subst red (cong (n +_) j) (SqRed⁺ n a fund) ≡ SqRed⁺ n b fund) (transportRefl _)
        path : Word.At.Data.word K n (a ∷ []) fund q p ≡ SqRed⁺ n q fund
        path = cong (λ e → subst red e (SqRed⁺ n a fund)) (isSetℕ _ _ (Word.output-degree n (a ∷ []) ∙ cong (n +_) p) (cong (n +_) j)) ∙ align j
      every : (w : S.Word) → Eq (S.word w)
      every ([] , h , p) = Empty.rec (¬-<-zero (subst (0 <_) (sym p) pos))
      every ((a ∷ []) , h , p) = singleton a p
      every ((zero ∷ b ∷ w) , h , p) = Empty.rec (¬-<-zero (h .fst))
      every ((suc i ∷ b ∷ w) , h , p) = composite (R.output n (b ∷ w)) i (above b w (h .snd .snd .fst))
        (Word.output-degree n (suc i ∷ b ∷ w) ∙ cong (n +_) p) (L.reduced-word n (b ∷ w) fund)
    faithful : f ≡ g
    faithful = kerGroup≡ A.tests (GroupHom≡ (funExt (Equality.At.agree S.Word (coHomRedGr (2 + N) ℤ/2 K) ℤ/2 S.reduced S.word S.reduced-word (f .fst) (g .fst) every)))
