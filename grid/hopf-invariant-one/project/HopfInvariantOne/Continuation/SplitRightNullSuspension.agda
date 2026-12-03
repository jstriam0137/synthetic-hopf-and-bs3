{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitRightNullSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; push; inl; inr)
open import Cubical.HITs.Susp.Base using (north; Susp; suspFun)
import HopfInvariantOne.Geometry.CofiberFactorNull as Original
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split
import HopfInvariantOne.Continuation.FactorNullSuspension as Factor

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (ls : b ∘∙ f ≡ f′ ∘∙ a) (fac : c ∘∙ t ≡ g′) where
  private module Q = Split.Construction f f′ g′ a b c t ls fac
  private module N = Factor.At (a .fst) (c .fst) (t .fst)
  private
    U = cofib∙ (a .fst)
    V = cofib∙ (c .fst)
    δ = C₀.connecting (c .fst)
    SquareData = (x : typ A) → g′ .fst (a .fst x) ≡ c .fst (t .fst (a .fst x))
    k k₀ : SquareData
    k x i = Q.right-square (~ i) .fst x
    k₀ x i = fac (~ i) .fst (a .fst x)
    fix : k ≡ k₀
    fix = funExt λ x → cong sym (Q.right-square-point x)
    raw : SquareData → U →∙ V
    raw = C₀.cofiber-map∙ (a .fst) (c .fst) ((t ∘∙ a) .fst) (g′ .fst)
    trim : (l : SquareData) (x : typ U) → δ (raw l .fst x) ≡ suspFun ((t ∘∙ a) .fst) (C₀.connecting (a .fst) x)
    trim l (inl tt) = refl
    trim l (inr _) = refl
    trim l (push x i) j = δ (compPath-filler (push (t .fst (a .fst x))) (cong inr (sym (l x))) (~ j) i)
    past : ∀ {ℓ₀ ℓ₁} {K : Type ℓ₀} {Y : Type ℓ₁} (v : K → Y) {y : Y} (h : (z : K) → v z ≡ y) {u v′ : K} (p : u ≡ v′) → cong v p ∙ h v′ ≡ h u
    past v h {u} = J (λ v′ p → cong v p ∙ h v′ ≡ h u) (sym (lUnit (h u)))
    read : typ U → (U →∙ V) → Susp (typ C)
    read x m = δ (m .fst x)
    factor = Original.Construction.factor-homotopy-null (a .fst) (c .fst) (t .fst) (g′ .fst) (cong fst fac)
    norm : cong raw fix ∙ factor ≡ Q.right-null
    norm = refl
    end : (x : typ U) → trim k₀ x ≡ N.trim (g′ .fst) (cong fst fac) x
    end (inl tt) = refl
    end (inr _) = refl
    end (push _ _) = refl
  target-trim = trim k
  abstract
    computes : (x : typ U) → cong (read x) Q.right-null ≡ target-trim x ∙ N.cone x
    computes x = cong (cong (read x)) (sym norm)
      ∙ cong-∙ (read x) (cong raw fix) factor
      ∙ cong (cong (read x ∘ raw) fix ∙_) (N.computes (g′ .fst) (cong fst fac) x ∙ cong (_∙ N.cone x) (sym (end x)))
      ∙ assoc (cong (read x ∘ raw) fix) (trim k₀ x) (N.cone x)
      ∙ cong (_∙ N.cone x) (past (read x ∘ raw) (λ l → trim l x) fix)
