{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalTotalConeCollapse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Path using (compPath→Square; compPathr-cancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.NaturalIteratedConeFields as Fields
import HopfInvariantOne.Geometry.NaturalTotalConeTriangleArrow as Arrow

module At {ℓ : Level} {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (u : B →∙ D) (v : C →∙ D) (s : u ∘∙ f ≡ v ∘∙ g) where
  module R = Fields.At f g u v s
  module S = R.S
  private
    module Vertex (a : typ A) where
      c = g .fst a
      e : Path R.V (inr (u .fst (f .fst a))) (inr (v .fst c))
      e i = inr (s i .fst a)
      r : Path R.V (inl tt) (inr (v .fst c))
      r = push c
      p = r ∙ sym e
      box : Square p r refl e
      box = compPath→Square {p = refl} {q = e} {r = p} {s = r} (sym (lUnit r) ∙ sym (compPathr-cancel e r))
      start end : singl (inl {f = λ (_ : typ C) → tt} {g = v .fst} tt)
      start = _ , p
      end = _ , r
      tr : start ≡ end
      tr i = e i , box i
      arrow = Arrow.At.result R.V (inl tt) start end tr
  collapse : typ S.P → cofib (f .fst)
  collapse (inl b) = inr b
  collapse (inr c) = inl tt
  collapse (push a i) = push a (~ i)
  square : (x : typ S.P) → inr (S.S.attachment .fst x) ≡ R.relative (collapse x)
  square (inl b) = refl
  square (inr c) = sym (push c)
  square (push a i) = Vertex.arrow a .fst i
  induced = Cof.cofiber-map∙ (S.S.attachment .fst) R.relative collapse inr square
  connecting : Cof.connecting∙ R.relative ∘∙ induced ≡ suspFun∙ collapse ∘∙ Cof.connecting∙ (S.S.attachment .fst)
  connecting = Cof.connecting-natural∙ (S.S.attachment .fst) R.relative collapse inr square

  module Post (Z : Pointed ℓ) (d : S.For.Data Z) where
    private
      module F = R.For Z
      m = d .fst
      l = d .snd .fst
      r = d .snd .snd .fst
      k = d .snd .snd .snd
      n = F.Inner.rec (pt Z , m , r)
      h : (x : cofib (f .fst)) → pt Z ≡ n (R.relative x)
      h = F.Outer.rec n (refl , l , λ a → Iso.fun (R.Vertex.rotate a n (l (f .fst a))) (k a))
    caps : (x : typ S.P) → h (collapse x) ∙ cong n (sym (square x)) ≡ S.For.cap Z d x
    caps (inl b) = sym (rUnit (l b))
    caps (inr c) = Arrow.unit-left (r c)
    caps (push a i) = Vertex.arrow a .snd n (l (f .fst a)) (k a) i
    commute : Iso.fun F.mapping d ∘∙ induced ≡ Iso.fun (S.For.mapping Z) d
    commute = Cof.extension-after-cofiber-map∙ (S.S.attachment .fst) R.relative collapse inr square (pt Z) n h
      ∙ cong (Cof.cofiber-extension∙ (S.S.attachment .fst) (pt Z) m) (funExt caps)
