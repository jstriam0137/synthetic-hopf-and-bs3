{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitHeadWedgeConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙; inl)
open import Cubical.HITs.Susp.Base using (suspFun)
import HopfInvariantOne.Geometry.WedgeEquivalence as WE
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.WedgeHeadInverse as Wedge
import HopfInvariantOne.Continuation.SplitHeadTotalConnecting as All

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (ls : b ∘∙ f ≡ f′ ∘∙ a) (fac : c ∘∙ t ≡ g′)
  (V : Pointed ℓ) (tail : cofib∙ (c .fst) ≃∙ V) where
  private module Full = All.At f f′ g′ a b c t ls fac using (module H; module T; latch; connects)
  open Full public using (latch)
  open Full.H public using (Whole)
  total = Full.T.S.S.Q
  attach = Full.T.S.S.attachment
  vertex = Full.T.induced
  private
    Cell = Full.H.H.C
    split = Full.H.Q.equivalence
    whole = compEquiv∙ split (WE.right Cell tail)
    δ = C₀.connecting (Full.H.Q.M.M.map .fst)
    module Back = Wedge.At Cell (cofib∙ (c .fst)) V Whole split tail Full.H.enter Full.H.reads
  enter : typ Cell → typ Whole
  enter x = ≃∙map (invEquiv∙ whole) .fst (inl x)
  abstract
    connects : (x : typ total) → δ (enter (vertex .fst x)) ≡ suspFun latch (C₀.connecting (attach .fst) x)
    connects x = cong δ (Back.section (vertex .fst x)) ∙ Full.connects x
  abstract
    named-entry : typ Cell → typ Whole
    named-entry = enter
    entry-computes : (x : typ Cell) → enter x ≡ named-entry x
    entry-computes x = refl
