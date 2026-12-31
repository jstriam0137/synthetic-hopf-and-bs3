{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FibreBoundaryNaturality where

-- The cofiber description of a fibre transgression is natural for
-- commutative squares of pointed maps, before any connectivity arguments.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection; pre-fiber; post-fiber)
open import HopfInvariantOne.Geometry.FiberCofiberEvaluation using (module Evaluation)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Sequence)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as LES

private
  module F (d : ℕ) = Exact.Functor ℤ/2 d

module Over {A B : Pointed₀} (f : A →∙ B) where
  module E = Evaluation f
  module C (d : ℕ) = Sequence (projection f) ℤ/2 d
  Boundary : (d : ℕ) → coHomRed d ℤ/2 (fiber∙ f) → coHomRed (suc d) ℤ/2 B → Type
  Boundary d x t = coHomFun∙ (suc d) E.evaluation t ≡ fst (C.connecting d) x

  abstract
    square : (d i : ℕ) (x : coHomRed d ℤ/2 (fiber∙ f)) (t : coHomRed (suc d) ℤ/2 B) →
      Boundary d x t → Boundary (d + i) (SqRed⁺ d i x) (SqRed⁺ (suc d) i t)
    square d i x t e = SqRed⁺-natural (suc d) i E.evaluation t
      ∙ cong (SqRed⁺ (suc d) i) e ∙ Connecting.Sq-connecting (projection f) d i x

record Map {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D) : Type where
  field
    h : fiber∙ f →∙ fiber∙ g
    projects : (y : typ (fiber∙ f)) → fst a (fst y) ≡ fst (fst h y)
    pulls : (d : ℕ) (x : coHomRed d ℤ/2 (fiber∙ g)) (t : coHomRed (suc d) ℤ/2 D) →
      Over.Boundary g d x t → Over.Boundary f d (coHomFun∙ d h x) (coHomFun∙ (suc d) b t)

module Strict {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D)
  (a : A →∙ C) (b : B →∙ D) (h : fiber∙ f →∙ fiber∙ g)
  (e : (y : typ (fiber∙ f)) → fst a (fst y) ≡ fst (fst h y)) where
  private
    module L = LES.At (projection f) (projection g) h a e using (module In; map)
    module E = Evaluation f using (evaluation; layer)
    module J = Evaluation g using (evaluation)

  build : ((z : typ E.layer) → fst b (fst E.evaluation z) ≡ fst J.evaluation (fst L.map z)) →
    Map f g a b
  Map.h (build k) = h
  Map.projects (build k) = e
  Map.pulls (build k) d x t l =
    F.compose (suc d) E.evaluation b t ∙ F.homotopy (suc d) _ (J.evaluation ∘∙ L.map) k t
      ∙ sym (F.compose (suc d) L.map J.evaluation t)
      ∙ cong (coHomFun∙ (suc d) L.map) l ∙ L.In.connecting-square ℤ/2 d x

module Pull {A B C : Pointed₀} (g : B →∙ C) (u : A →∙ B) where
  private
    h = pre-fiber g u
    module E = Evaluation g using (evaluation)
    module S = Strict (g ∘∙ u) g u (idfun∙ C) h (λ y → refl) using (build)

  pre : Map (g ∘∙ u) g u (idfun∙ C)
  pre = S.build λ { (inl tt) → refl ; (inr x) → refl
    ; (push y j) → λ i → (rUnit (sym (snd y))
      ∙ sym (cong-∙ (fst E.evaluation) (push (fst h y)) refl)) i j }

module Push {A B : Pointed₀} (f : A →∙ B) {C : Type} (v : typ B → C) where
  private
    D : Pointed₀
    D = C , v (pt B)
    u : B →∙ D
    u = v , refl
    h = post-fiber f u
    module E = Evaluation (u ∘∙ f) using (evaluation)
    module S = Strict f (u ∘∙ f) (idfun∙ A) u h (λ y → refl) using (build)

  post : Map f (u ∘∙ f) (idfun∙ A) u
  post = S.build λ { (inl tt) → refl ; (inr x) → refl
    ; (push y j) → λ i → (cong sym (rUnit (cong v (snd y)))
      ∙ rUnit (sym (snd (fst h y)))
      ∙ sym (cong-∙ (fst E.evaluation) (push (fst h y)) refl)) i j }

module Square {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
  (e : b ∘∙ f ≡ g ∘∙ a) where
  private
    P : Map f (g ∘∙ a) (idfun∙ A) b
    P = subst (λ u → Map f u (idfun∙ A) b) e (post b)
      where
      post : (v : B →∙ D) → Map f (v ∘∙ f) (idfun∙ A) v
      post = →∙J (λ z v → Map f (v ∘∙ f) (idfun∙ A) v) (Push.post f)
    module M = Map P using (h; projects; pulls)
    module N = Map (Pull.pre g a) using (h; projects; pulls)

  abstract
    natural : Map f g a b
    Map.h natural = N.h ∘∙ M.h
    Map.projects natural y = cong (fst a) (M.projects y) ∙ N.projects (fst M.h y)
    Map.pulls natural d x t l =
      cong (coHomFun∙ (suc d) (Evaluation.evaluation f))
        (cong (coHomFun∙ (suc d) b) (sym (F.identity (suc d) D t)))
      ∙ M.pulls d (coHomFun∙ d N.h x) (coHomFun∙ (suc d) (idfun∙ D) t) (N.pulls d x t l)
      ∙ cong (fst (Over.C.connecting f d)) (F.compose d M.h N.h x)
