{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictLoopFiberAxis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (isEquiv; compEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel; ∙∙lCancel; ∙∙lCancel-fill)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.Homotopy.Group.LES as LES
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.RawArrowSquareNaturality as R
import HopfInvariantOne.Geometry.RawLoopedFiberCoordinate as Raw

private
  adjust : {A B : Pointed₀} (f g : A →∙ B) (e : f ≡ g) (x : typ A) (p : f .fst x ≡ pt B) →
    F.ArrowPath.on-fiber f g e .fst (x , p) ≡ (x , sym (λ i → e i .fst x) ∙ p)
  adjust {A} {B} f g e = J (λ g e → (x : typ A) (p : f .fst x ≡ pt B) →
    F.ArrowPath.on-fiber f g e .fst (x , p) ≡ (x , sym (λ i → e i .fst x) ∙ p))
    (λ x p → cong (λ h → h .fst (x , p)) (R.pointed-transport-refl (fiber∙ f)) ∙ cong (x ,_) (lUnit p)) e

module At (Y : Pointed₀) (P : Type₀) (q : typ Y → P) where
  B : Pointed₀
  B = P , q (pt Y)
  F₀ = fiber∙ {A = Y} {B = B} (q , refl)
  p : F₀ →∙ Y
  p = fst , refl
  raw : Ω F₀ →∙ Ω Y
  raw = cong fst , refl
  eq : idfun∙ (Ω Y) ∘∙ Ω→ p ≡ raw ∘∙ idfun∙ (Ω F₀)
  eq i .fst v = rUnit (cong fst v) (~ i)
  eq i .snd = (λ j → rUnit (refl {x = pt Y}) (~ (i ∨ j))) ∙ refl
  module M = F.Square (Ω→ p) raw (idfun∙ (Ω F₀)) (idfun∙ (Ω Y)) eq using (on-fiber)
  high-axis : typ (Ω (Ω B)) → typ (Ω (fiber∙ p))
  high-axis v i = (pt Y , v i) , refl
  native-axis : typ (Ω (Ω B)) → typ (fiber∙ (Ω→ p))
  native-axis v = Iso.fun (LES.ΩFibreIso p) (high-axis v)
  private
    z = pt Y
    w = Ω→ p .snd
    s = LES.→∙∙lCancel {x = z} refl refl refl
    normalize : s ≡ w
    normalize i j r = hcomp (λ k → λ { (i = i0) → LES.→∙∙lCancel-fill (refl {x = z}) refl refl k j r
        ; (i = i1) → ∙∙lCancel-fill (refl {x = z}) j r k
        ; (j = i0) → rUnit (refl {x = z}) k r ; (j = i1) → z ; (r = i0) → z ; (r = i1) → z }) z
  abstract
    native-to-raw : (v : typ (Ω (Ω B))) → M.on-fiber .fst (native-axis v) ≡ Raw.At.axis Y P q v
    native-to-raw v = cong (F.pre-fiber raw (idfun∙ (Ω F₀)) .fst)
      (adjust (idfun∙ (Ω Y) ∘∙ Ω→ p) (raw ∘∙ idfun∙ (Ω F₀)) eq a (s ∙ refl))
      ∙ cong close (cong (sym w ∙_) (sym (rUnit s) ∙ normalize) ∙ lCancel w)
      where
      a : typ (Ω F₀)
      a i = pt Y , v i
      close : (refl {x = pt Y} ≡ refl) → typ (fiber∙ raw)
      close t = a , t
