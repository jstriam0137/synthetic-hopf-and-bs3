{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenProductSeparation where

-- A product of degrees eleven and seven is late in the tower,
-- whereas η*η² has already been seen in filtration four. The
-- only further test needed for vanishing is multiplication by η.

open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π')

private module EighteenProductFiltration where
  -- Stem-eleven classes lift through filtration five. Keep this
  -- lift after multiplication by any class in stem seven.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import StableTower
  open import NuStarPrimary using (module P)
  import FilteredPrecomposition
  import StableTimeline
  import EighteenTail as Tail

  S = S₊∙ 46

  module At (t : T₁₂) (g : S₊∙ 64 →∙ S₊∙ 57) where
    open StableTimeline.Over t using
      (module B₀; module C₀; module B₁; module C₁; module B₂; module C₂; module B₃; module C₃;
       module B₄; module C₄; X₅)
    open Tail.Over t using (f₁; f₂; f₃; f₄; f₅)
    module W = FilteredPrecomposition.At 56 63 g using (module Into; pre)
    module L = W.Into f₅ using (previous)

    abstract
      lift : (x : π' 57 S) → isInIm f₅ (fst P.binary (W.pre {S} x))
      lift = L.previous B₀.S.projection P.binary (C₀.all 56 tt)
        (L.previous B₁.S.projection f₁ (C₁.all 56 tt)
          (L.previous B₂.S.projection f₂ (C₂.all 56 tt)
            (L.previous B₃.S.projection f₃ (C₃.all 56 tt)
              (L.previous B₄.S.projection f₄ (C₄.all 56 tt)
                (λ x → T.∣ W.pre {X₅} x , refl ∣₁)))))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Sum.Base as Sum using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import StableTower using (exists₁₂; T₁₂)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈)
open import ThreeByThree using (Period)
open import DyadicScale using (doubles)
open import EighteenOdd using (trivial)
open import Cubical.Data.Sigma using (≡-×)
open import EighteenTail using (sep; module Over)
open import NineteenEtaAction using (by-eta)
import EighteenEtaKernel as K
import EtaStarSecondProduct as M
private module F = EighteenProductFiltration using (module At; S)
import EighteenProductBound as B
import FilteredPrecomposition
open IsGroupHom

private
  module X = GroupStr (snd G₁₈)
  module U = B.In P.binary sep using (products)

abstract
  injective : (x y : fst G₁₈) → fst P.binary x ≡ fst P.binary y → x ≡ y
  injective x y p = sym (secEq (fst P.chart) x)
    ∙ cong (fst (fst P.chart)) (≡-× p (trivial _ _)) ∙ secEq (fst P.chart) y

  zero : (x : fst G₁₈) → isInKer P.binary x → x ≡ X.1g
  zero x p = injective x X.1g (p ∙ sym (pres1 (snd P.binary)))

  classify : (x : fst G₁₈) → Period 2 G₁₈ x → isInKer by-eta x →
    ((fst P.binary x ≡ M.η*η²) → Empty.⊥) → x ≡ X.1g
  classify x p q h = Sum.rec (zero x) (λ t → Empty.rec (h (t ∙ sym K.eta-star))) (K.cases x p q)

  disjoint : (t : T₁₂) → isInIm (Over.f₅ t) M.η*η² → Empty.⊥
  disjoint t = T.rec Empty.isProp⊥ (λ { (v , r) → M.Over.early t v (sym r) })

  late : (y : fst A) → ((t : T₁₂) → isInIm (Over.f₅ t) y) → y ≡ M.η*η² → Empty.⊥
  late y h r = T.rec Empty.isProp⊥ (λ t → disjoint t (subst (isInIm (Over.f₅ t)) r (h t))) exists₁₂

module By (g : S₊∙ 64 →∙ S₊∙ 57) where
  module W = FilteredPrecomposition.At 56 63 g using (pre)
  pre = W.pre {F.S}
  abstract
    period-two : (x : π' 57 F.S) → Period 2 G₁₈ (pre x)
    period-two x = sym (doubles G₁₈ 1 (pre x)) ∙ zero _ (U.products g x)

    test : (x : π' 57 F.S) → isInKer by-eta (pre x) → pre x ≡ X.1g
    test x q = classify (pre x) (period-two x) q
      (late (fst P.binary (pre x)) (λ t → F.At.lift t g x))
