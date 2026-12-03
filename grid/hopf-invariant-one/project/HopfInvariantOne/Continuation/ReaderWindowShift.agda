{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderWindowShift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; isSetℕ)
open import Cubical.Homotopy.Loopspace using (Ω^→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.CanonicalTowerLoopShift as Loop
import HopfInvariantOne.Geometry.ShiftedTowerWindow as W
import HopfInvariantOne.Geometry.IteratedHeterogeneousSecondaryShift as Shift
import HopfInvariantOne.Geometry.SingleLoopSecondaryShift as One
import HopfInvariantOne.Geometry.IteratedSuspendedEvaluation as Grade
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteWindowNaturality as Map
import HopfInvariantOne.Continuation.ReaderShiftStep as R

private
  Π : Pointed₀ → ℕ → Type₀
  Π X n = πAb n X .fst
  interchange : (F : ℕ → Type₀) {i j k t : ℕ} (a : i ≡ j) (b : j ≡ t) (c : i ≡ k) (d : k ≡ t)
    (x : F i) → subst F b (subst F a x) ≡ subst F d (subst F c x)
  interchange F a b c d x = sym (substComposite F a b x) ∙ cong (λ z → subst F z x) (isSetℕ _ _ _ _)
    ∙ substComposite F c d x

module At (t : TowerSix ℓ-zero) where
  private
    module T = TowerSix t
    module S = Shift.At t
  module Source where
    private
      k : ℕ → ℕ
      k n = 2 + n
      f = T.i₁
      F : Pointed₀
      F = fiber∙ f
      aligned : (r n : ℕ) → r + k n ≡ k (r + n)
      aligned = Grade.degree
      middle = λ {r n j} (u : Map.SecondaryWindowMap (W.Window.window (Loop.loop-tower r t) n) (W.Window.window t j)) →
        H.ChainMap.onMiddle (Map.SecondaryWindowMap.source-map u) .fst
    abstract
      computes : (r n : ℕ) (s : S.Steps r n) (x : Π (fiber∙ (Ω^→ r f)) (k n)) →
        middle {r} {n} {r + n} (S.build r n s) x ≡ subst (Π F) (aligned r n) (R.relative r (k n) f x)
      computes zero n s x = sym (R.base (k n) f x) ∙ sym (transportRefl (R.relative 0 (k n) f x))
      computes (suc r) n ((p , q , j , z) , tail) x =
        sym (substCommSlice maps (λ d → Π F (k d)) (λ d u → middle {suc r} {n} {d} u x) h composite)
        ∙ cong (subst (λ d → Π F (k d)) h) (computes r (suc n) tail y)
        ∙ interchange (Π F) (aligned r (suc n)) (cong k h) (+-suc r (k n)) (aligned (suc r) n) (R.relative r (suc (k n)) f y)
        ∙ cong (subst (Π F) (aligned (suc r) n)) (sym (R.step r (k n) f x))
        where
        h : r + suc n ≡ suc (r + n)
        h = +-suc r n
        maps : ℕ → Type₀
        maps d = Map.SecondaryWindowMap (W.Window.window (Loop.loop-tower (suc r) t) n) (W.Window.window t d)
        y : Π (fiber∙ (Ω^→ r f)) (suc (k n))
        y = R.relative 1 (k n) (Ω^→ r f) x
        composite : maps (r + suc n)
        composite = Map.compose-window-maps (One.At.From.window (Loop.loop-tower r t) n p q j z) (S.build r (suc n) tail)
  module Target where
    private
      k : ℕ → ℕ
      k n = 1 + n
      f = T.i₃
      F : Pointed₀
      F = fiber∙ f
      aligned : (r n : ℕ) → r + k n ≡ k (r + n)
      aligned = +-suc
      middle = λ {r n j} (u : Map.SecondaryWindowMap (W.Window.window (Loop.loop-tower r t) n) (W.Window.window t j)) →
        H.ChainMap.onMiddle (Map.SecondaryWindowMap.target-map u) .fst
    abstract
      computes : (r n : ℕ) (s : S.Steps r n) (x : Π (fiber∙ (Ω^→ r f)) (k n)) →
        middle {r} {n} {r + n} (S.build r n s) x ≡ subst (Π F) (aligned r n) (R.relative r (k n) f x)
      computes zero n s x = sym (R.base (k n) f x) ∙ sym (transportRefl (R.relative 0 (k n) f x))
      computes (suc r) n ((p , q , j , z) , tail) x =
        sym (substCommSlice maps (λ d → Π F (k d)) (λ d u → middle {suc r} {n} {d} u x) h composite)
        ∙ cong (subst (λ d → Π F (k d)) h) (computes r (suc n) tail y)
        ∙ interchange (Π F) (aligned r (suc n)) (cong k h) (+-suc r (k n)) (aligned (suc r) n) (R.relative r (suc (k n)) f y)
        ∙ cong (subst (Π F) (aligned (suc r) n)) (sym (R.step r (k n) f x))
        where
        h : r + suc n ≡ suc (r + n)
        h = +-suc r n
        maps : ℕ → Type₀
        maps d = Map.SecondaryWindowMap (W.Window.window (Loop.loop-tower (suc r) t) n) (W.Window.window t d)
        y : Π (fiber∙ (Ω^→ r f)) (suc (k n))
        y = R.relative 1 (k n) (Ω^→ r f) x
        composite : maps (r + suc n)
        composite = Map.compose-window-maps (One.At.From.window (Loop.loop-tower r t) n p q j z) (S.build r (suc n) tail)
