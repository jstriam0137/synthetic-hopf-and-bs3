{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiberBoundaryNaturality where

-- A square that commutes by a specified homotopy induces a map
-- of stable fibre sequences. Its value on the empty cone is allowed
-- to be pointed only up to the originally given basepoint path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Eval
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import StableFiberCohomology as LES

module Along {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
  (α : (x : typ A) → fst g (fst a x) ≡ fst b (fst f x)) where
  onFiber : typ (fiber∙ f) → typ (fiber∙ g)
  onFiber z = fst a (fst z) , α (fst z) ∙ (cong (fst b) (snd z) ∙ snd b)

  module For (u : fiber∙ f →∙ fiber∙ g) (formula : (z : typ (fiber∙ f)) → fst u z ≡ onFiber z) where
    private
      module F = Eval.Evaluation f using (evaluation; fiber-inclusion; layer)
      module G = Eval.Evaluation g using (evaluation; fiber-inclusion)
      v : fiber∙ f →∙ fiber∙ g
      v = onFiber , sym (formula _) ∙ snd u
      module Sq = Square.At F.fiber-inclusion G.fiber-inclusion v a (λ _ → refl) using (module In; map)

      square : (z : typ F.layer) → fst G.evaluation (fst Sq.map z) ≡ fst b (fst F.evaluation z)
      square (inl tt) = sym (snd b)
      square (inr x) = α x
      square (push z j) i = hcomp (λ k → λ
        { (j = i0) → snd b (~ i)
        ; (j = i1) → α (fst z) i
        ; (i = i0) → fst G.evaluation (rUnit (push (onFiber z)) k j)
        ; (i = i1) → fst b (snd z (~ j)) })
        (compPath-filler' (α (fst z)) (compPath-filler (cong (fst b) (snd z)) (snd b) (~ i)) (~ i) (~ j))

    module Degree (V : AbGroup ℓ-zero) (d : ℕ) where
      private
        module E = Exact.Functor V (suc d) using (compose; homotopy)
        module H = Exact.Functor V d using (homotopy)

      abstract
        triangle : (z : coHomRed (suc d) V D) →
          coHomFun∙ (suc d) Sq.map (coHomFun∙ (suc d) G.evaluation z) ≡
          coHomFun∙ (suc d) F.evaluation (coHomFun∙ (suc d) b z)
        triangle z = E.compose Sq.map G.evaluation z
          ∙ E.homotopy (G.evaluation ∘∙ Sq.map) (b ∘∙ F.evaluation) square z
          ∙ sym (E.compose F.evaluation b z)

      module Range (m n : ℕ)
        (ca : isConnected (2 + m) (typ A)) (cb : isConnected (3 + m) (typ B))
        (cc : isConnected (2 + n) (typ C)) (cd : isConnected (3 + n) (typ D))
        (p : suc d ≤ suc m + suc m) (q : suc d ≤ suc n + suc n) where
        private
          module I = LES.At.Range m f ca cb V d p using (module D; module High; δ)
          module J = LES.At.Range n g cc cd V d q using (boundary; δ)
        abstract
          natural : (x : coHomRed d V (fiber∙ g)) →
            coHomFun∙ (suc d) b (fst J.δ x) ≡ fst I.δ (coHomFun∙ d u x)
          natural x = sym (retEq (fst I.High.iso) _)
            ∙ cong I.High.down (sym (triangle (fst J.δ x))
              ∙ cong (coHomFun∙ (suc d) Sq.map) (J.boundary x)
              ∙ Sq.In.connecting-square V d x
              ∙ cong (fst I.D.connecting) (sym (H.homotopy u v formula x)))
