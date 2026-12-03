{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeLoopSquareNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; cong-∙)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Q
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as Cogap
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.RawArrowSquareNaturality as Raw

private
  path-fiber : {A B : Pointed₀} (f g : A →∙ B) (e : f ≡ g) (x : typ A) (p : f .fst x ≡ pt B) →
    F.ArrowPath.on-fiber f g e .fst (x , p) ≡ (x , sym (λ i → e i .fst x) ∙ p)
  path-fiber {A} {B} f g e = J (λ g e → (x : typ A) (p : f .fst x ≡ pt B) →
    F.ArrowPath.on-fiber f g e .fst (x , p) ≡ (x , sym (λ i → e i .fst x) ∙ p))
    (λ x p → cong (λ h → h .fst (x , p)) (Raw.pointed-transport-refl (fiber∙ f)) ∙ cong (x ,_) (lUnit p)) e

module At {A B A' B' : Pointed₀} (f : A →∙ B) (g : A' →∙ B') (a : A →∙ A') (b : B →∙ B') (e : b ∘∙ f ≡ g ∘∙ a) where
  module C = Q.Construction f g a b e using (map; quotient-square)
  module T = F.Square f g a b e using (on-fiber)
  module P = Cogap.Cogap f using (relative-loop; quotient)
  module R = Cogap.Cogap g using (relative-loop; quotient)
  private
    target-in : typ B' → typ (PointedArrow.Cofiber g)
    target-in = inr
    shell : (y : typ A') → pt (PointedArrow.Cofiber g) ≡ target-in (g .fst y)
    shell = push
    sq : (x : typ A) → b .fst (f .fst x) ≡ g .fst (a .fst x)
    sq = λ x i → e i .fst x
    base : cong (C.map .fst) (P.quotient .snd) ≡ cong target-in (b .snd) ∙ R.quotient .snd
    base = rUnit (cong (C.map .fst) (P.quotient .snd)) ∙ λ i → C.quotient-square i .snd
    coordinate : (x : typ A) (p : f .fst x ≡ pt B) →
      T.on-fiber .fst (x , p) ≡ (a .fst x , sym (sq x) ∙ (cong (b .fst) p ∙ b .snd))
    coordinate x p = cong (F.pre-fiber g a .fst) (path-fiber (b ∘∙ f) (g ∘∙ a) e x (cong (b .fst) p ∙ b .snd))
    point : (x : typ A) (p : f .fst x ≡ pt B) → Ω→ C.map .fst (P.relative-loop .fst (x , p)) ≡ R.relative-loop .fst (T.on-fiber .fst (x , p))
    point x p = sym (rUnit (cong (C.map .fst) (P.relative-loop .fst (x , p))))
      ∙ cong-∙ (C.map .fst) (push x) (cong inr p ∙ P.quotient .snd)
      ∙ cong ((l ∙ t) ∙_) (cong-∙ (C.map .fst) (cong inr p) (P.quotient .snd) ∙ cong (m ∙_) base)
      ∙ sym (assoc l t (m ∙ (v ∙ z)))
      ∙ cong (l ∙_) (cong (t ∙_) (assoc m v z) ∙ assoc t (m ∙ v) z
        ∙ cong (_∙ z) (cong (t ∙_) (sym (cong-∙ target-in (cong (b .fst) p) (b .snd)))
          ∙ sym (cong-∙ target-in (sym (sq x)) (cong (b .fst) p ∙ b .snd))))
      ∙ cong (R.relative-loop .fst) (sym (coordinate x p))
      where
      l = shell (a .fst x)
      t = cong target-in (sym (sq x))
      m = cong target-in (cong (b .fst) p)
      v = cong target-in (b .snd)
      z = R.quotient .snd
  -- On each relative element this compares the pushed path, the image of
  -- its fiber null, and the entire pointed correction of the quotient map.
  square : Ω→ C.map ∘∙ P.relative-loop ≡ R.relative-loop ∘∙ T.on-fiber
  square = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ { (x , p) → point x p })
