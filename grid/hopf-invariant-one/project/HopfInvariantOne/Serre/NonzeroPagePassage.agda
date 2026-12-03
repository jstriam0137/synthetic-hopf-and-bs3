{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.NonzeroPagePassage where

-- A nonzero class, between zero neighbors, gives a genuine cycle and
-- a nonzero literal quotient representative. As soon as the next group
-- is an F₂ line, that class is any specified nonzero element of it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.IteratedStableExactCouple as Iter
import HopfInvariantOne.Serre.DerivedStableHomology as D
import HopfInvariantOne.Serre.ActualPageRepresentatives as R
import HopfInvariantOne.Serre.IsolatedNextPage as Old
import HopfInvariantOne.Serre.EntryNextPage as Window

Nonzero : ∀ {ℓ} (A : AbGroup ℓ) → A .fst → Type ℓ
Nonzero A x = x ≡ AbGroupStr.0g (A .snd) → Empty.⊥

abstract
  image-nonzero : ∀ {ℓ ℓ'} {A : AbGroup ℓ} {B : AbGroup ℓ'} (e : AbGroupEquiv A B) x
    → Nonzero A x → Nonzero B (e .fst .fst x)
  image-nonzero e x nz p = nz (sym (retEq (e .fst) x)
    ∙ cong (invEq (e .fst)) (p ∙ sym (IsGroupHom.pres1 (e .snd))) ∙ retEq (e .fst) _)

  nonzero-unique : ∀ {ℓ} {A : AbGroup ℓ} (e : AbGroupEquiv A ℤ/2) (x y : A .fst)
    → Nonzero A x → Nonzero A y → x ≡ y
  nonzero-unique e x y nx ny = sym (retEq (e .fst) x)
    ∙ cong (invEq (e .fst)) (is-one (e .fst .fst x) (image-nonzero e x nx)
                          ∙ sym (is-one (e .fst .fst y) (image-nonzero e y ny)))
    ∙ retEq (e .fst) y
    where
    is-one : ∀ v → Nonzero ℤ/2 v → v ≡ fone
    is-one = ℤ/2-elim (λ no → Empty.rec (no refl)) (λ _ → refl)

  zero-target : ∀ {ℓ} {A B : AbGroup ℓ} (f : AbGroupHom A B)
    → isContr (A .fst) → isSurjective f → isContr (B .fst)
  zero-target {A = A} {B} f a0 onto = AbGroupStr.0g (B .snd) , λ y →
    PT.rec (AbGroupStr.is-set (B .snd) _ _) (λ { (x , equal) →
      sym (IsGroupHom.pres1 (f .snd)) ∙ cong (f .fst) (isContr→isProp a0 _ x) ∙ equal }) (onto y)

module Raw {ℓ} (C : Couple 0 ℓ) (r N k t : ℕ) where
  module I = Iter.Construction C using (page; module Page)
  module Cmp = D.Comparison (I.page r) N k (suc t) using (module T; onto-kernel; onto-kernel-surjective)
  module S = R.Step C r N (suc (r + k)) t
  module L = Old.Local Cmp.T.complex using (class-injective)

  abstract
    passage : isContr (I.Page.Layer r N k (suc t) .fst)
      → isContr (I.Page.Layer r (2 + N) (advance r (advance r k)) (suc t) .fst)
      → AbGroupEquiv S.After ℤ/2 → ∀ x y → Nonzero S.Before x → Nonzero S.After y → S.Continues x y
    passage incoming outgoing line x y nx ny .S.Continues.closed = isContr→isProp outgoing _ _
    passage incoming outgoing line x y nx ny .S.Continues.representative =
      nonzero-unique line _ y (image-nonzero (S.D.actual-quotient N (suc (r + k)) t) _ nonzero-class) ny
      where
      closed : isInKer S.d x
      closed = isContr→isProp outgoing _ _
      nonzero-class : Nonzero Cmp.T.H.Homology (Cmp.T.H.class (x , closed))
      nonzero-class null = nx (cong fst (L.class-injective
        (zero-target Cmp.onto-kernel incoming Cmp.onto-kernel-surjective) (x , closed) null))

module At {ℓ} (C : Couple 0 ℓ) (r u p b : ℕ) where
  module W = Window.At C r u p b using (t; N; q; k; Incoming; Outgoing)
  module I = Iter.Construction C using (module Page)
  module H (j : ℕ) = R.Step C r W.N j W.t using (Before; After; Continues)
  module S = H W.q
  private
    idx = Window.next-index r u p
    Out : ℕ → Type ℓ
    Out j = isContr (I.Page.Layer r (2 + W.N) (advance r (suc j)) (suc W.t) .fst)
    Goal : ℕ → Type ℓ
    Goal j = Out j → AbGroupEquiv (H.After j) ℤ/2
      → ∀ x y → Nonzero (H.Before j) x → Nonzero (H.After j) y → H.Continues j x y
  abstract
    passage : isContr (W.Incoming .fst) → isContr (W.Outgoing .fst) → AbGroupEquiv S.After ℤ/2
      → ∀ x y → Nonzero S.Before x → Nonzero S.After y → S.Continues x y
    passage incoming outgoing = subst Goal idx (Raw.passage C r W.N W.k W.t incoming)
      (subst Out idx outgoing)
