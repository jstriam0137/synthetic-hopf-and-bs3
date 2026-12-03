{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitHeadTotalConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun)
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.SplitHeadTotalFields as Fields

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (ls : b ∘∙ f ≡ f′ ∘∙ a) (fac : c ∘∙ t ≡ g′) where
  module K = Fields.At f f′ g′ a b c t ls fac
  module T = K.T
  module H = K.H.P
  Z = Susp∙ H.W.Span
  latch : typ T.S.P → H.W.Span
  latch (inl x) = inr (t .fst x)
  latch (inr y) = inl y
  latch (push x i) = push x (~ i)
  private
    module M = T.S.For Z
    cap : (x : typ T.S.P) → M.cap K.data₀ x ≡ merid (latch x)
    cap (inl _) = refl
    cap (inr _) = refl
    cap (push _ _) = refl
    evaluates : (x : typ T.S.S.Q) → Iso.fun M.mapping K.data₀ .fst x ≡ suspFun latch (C₀.connecting (T.S.S.attachment .fst) x)
    evaluates (inl tt) = refl
    evaluates (inr _) = refl
    evaluates (push z i) k = cap z k i
  abstract
    connects : (x : typ T.S.S.Q) →
      C₀.connecting (H.Q.M.M.map .fst) (H.enter (T.induced .fst x)) ≡ suspFun latch (C₀.connecting (T.S.S.attachment .fst) x)
    connects x = H.connecting _ ∙ K.reads _ ∙ (λ i → T.Post.commute Z K.data₀ i .fst x) ∙ evaluates x
