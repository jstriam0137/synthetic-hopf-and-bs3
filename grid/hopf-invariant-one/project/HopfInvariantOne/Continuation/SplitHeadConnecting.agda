{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitHeadConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as CE
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split
import HopfInvariantOne.Continuation.CofiberPushoutConnectingCoordinates as Coord
import HopfInvariantOne.Continuation.NullArmHeadSection as Head

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (ls : b ∘∙ f ≡ f′ ∘∙ a) (fac : c ∘∙ t ≡ g′) where
  module Q = Split.Construction f f′ g′ a b c t ls fac
  private module M = Q.M
  private module R = M.R
  module W = Coord.At (f .fst) ((t ∘∙ a) .fst) (f′ .fst) (g′ .fst)
    (a .fst) (b .fst) (c .fst) (λ x i → ls i .fst x) (λ x i → Q.right-square i .fst x)
  module H = Head.At R.left-cofiber-map R.right-cofiber-map Q.right-null
  Whole = cofib∙ (M.M.map .fst)
  private
    module Change = CE.Construction (M.M.map .fst) R.map (idEquiv _) (idEquiv _) (funExt⁻ M.underlying-map)
    δ = Cof.connecting (M.M.map .fst)
    δr = Cof.connecting R.map
    down = ≃∙map (invEquiv∙ M.equivalence)
    norm : (x : typ Whole) → δ x ≡ δr (Change.cofiberEquiv .fst .fst x)
    norm (inl tt) = refl
    norm (inr _) = refl
    norm (push z i) k = Cof.connecting R.map (compPath-filler (push z) (λ j → inr (funExt⁻ M.underlying-map z (~ j))) k i)
    simplify : (z : typ Whole) → δ z ≡ W.column (≃∙map M.equivalence .fst z)
    simplify z = norm z ∙ W.computes (Change.cofiberEquiv .fst .fst z)
  enter : typ H.C → typ Whole
  enter z = down .fst (H.head z)
  abstract
    reads : (z : typ H.C) → Q.equivalence .fst .fst (enter z) ≡ inl z
    reads z = cong (≃∙map Q.W.equivalence .fst) (λ i → ≃∙→ret/sec∙ M.equivalence .snd i .fst (H.head z)) ∙ H.reads z
    connecting : (z : typ H.C) → δ (enter z) ≡ W.column (H.head z)
    connecting z = simplify (enter z) ∙ cong W.column (λ i → ≃∙→ret/sec∙ M.equivalence .snd i .fst (H.head z))
