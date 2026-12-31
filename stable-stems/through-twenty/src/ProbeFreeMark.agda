{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeMark where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import SuspendedProjectiveClass using (K)

private module ProbeFreePullback where
  open IsGroupHom

  -- The specialized fibre is still 52-connected. It will retain
  -- a specified lift through the lowest two coordinates.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
  open import ReflectedCoextension using (point)
  open import ProbeFreeDomain using (B; L; A; R; insert; module I; module J)
  import ProbePartialFibre as P

  abstract
    cL : isConnected 52 (typ L)
    cL = connected-sigma {A = typ A} {B = λ _ → typ R} 52
      (connected-sigma {A = typ I.Z} {B = λ _ → typ (K 51)} 52 (isConnectedKn 50) (λ _ → isConnectedEM 51))
      (λ _ → connected-sigma {A = typ (K 61)} {B = λ _ → typ J.Z} 52
        (isConnectedSubtr 52 10 (isConnectedEM 61)) (λ _ → isConnectedSubtr 52 12 (isConnectedKn 62)))

  module Over (f : B →∙ P.Y) (u : L →∙ P.Y)
    (eq : (a : typ L) → fst f (fst insert a) ≡ fst u a) where
    F = fiber∙ f
    F₀ = fiber∙ u
    p : F →∙ B
    p = fst , refl
    p₀ : F₀ →∙ L
    p₀ = fst , refl

    abstract
      exists : T.∥ Σ[ y ∈ (F₀ →∙ F) ] p ∘∙ y ≡ insert ∘∙ p₀ ∥₁
      exists = T.map (λ l → PointedLift.pointed-lift f (insert ∘∙ p₀) l ,
        PointedLift.lift-square f (insert ∘∙ p₀) l)
        (Iso.fun ST.PathIdTrunc₀Iso (point (isConnectedSubtr 3 53 P.cY)
          (f ∘∙ (insert ∘∙ p₀)) (const∙ F₀ P.Y)
          (funExt λ a → eq (fst a) ∙ snd a)))

open IsGroupHom

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
import LoopFamilyReadout as Layer
import ProbePartialFibre as PF
import TwentyRelativeDomain
import ProbeFreeSpecialize
open import ProbeFreeDomain using (B; L; x; v; w; insert)
open import LoopFiberBoundary using (proj)
import MarkedLoopAxis
import MarkedLowStage

abstract
  paste : {A A′ B B′ C D : Pointed₀} (f : A →∙ B) (g : B′ →∙ D) (i : C →∙ A′)
    (j : A′ →∙ B) (u : A →∙ B′) (v : C →∙ A) (w : B →∙ D) →
    g ∘∙ u ≡ w ∘∙ f → f ∘∙ v ≡ j ∘∙ i → g ∘∙ (u ∘∙ v) ≡ (w ∘∙ j) ∘∙ i
  paste f g i j u v w r e = sym (∘∙-assoc g u v) ∙ cong (_∘∙ v) r ∙ ∘∙-assoc w f v
    ∙ cong (w ∘∙_) e ∙ sym (∘∙-assoc w j i)

  paste-cut : {A A′ B B′ C D : Pointed₀} (f : A →∙ B) (g : B′ →∙ D) (i : C →∙ A′)
    (j : A′ →∙ B) (u : A →∙ B′) (v : C →∙ A) (w : B →∙ D) (k : A′ →∙ B′) (j₀ : A′ →∙ D) →
    g ∘∙ u ≡ w ∘∙ f → f ∘∙ v ≡ j ∘∙ i → w ∘∙ j ≡ j₀ → g ∘∙ k ≡ j₀ → g ∘∙ (u ∘∙ v) ≡ g ∘∙ (k ∘∙ i)
  paste-cut f g i j u v w k j₀ r e a b = paste f g i j u v w r e
    ∙ cong (_∘∙ i) (a ∙ sym b) ∙ ∘∙-assoc g k i

module Over {W : Pointed₀} (a : W →∙ Layer.L) (o₃ : Observations (fiber∙ a) (coordinates P3)) where
  X₃ = fiber∙ a
  module C = TwentyRelativeDomain.On false X₃ o₃
  private module A = PF.At C.adjusted using (module Over; evaluate)
  open ProbeFreeSpecialize.Over a using (j; specializes)
  β : B →∙ C.B
  fst β u = fst j u , fst ProbeFreeDomain.s u
  snd β i = snd j i , snd ProbeFreeDomain.s i
  f : B →∙ PF.Y
  f = A.evaluate ∘∙ β
  F = fiber∙ f
  p : F →∙ B
  p = fst , refl
  module D = MarkedLowStage.Over X₃ o₃
  F₀ : Pointed₀
  F₀ = A.Over.F L (β ∘∙ insert)
  p₀ : F₀ →∙ L
  p₀ = A.Over.p L (β ∘∙ insert)

  abstract
    connected : isConnected 52 (typ F₀)
    connected = A.Over.connected L (β ∘∙ insert) ProbeFreePullback.cL

    pullback : T.∥ Σ[ y ∈ (F₀ →∙ F) ] p ∘∙ y ≡ insert ∘∙ p₀ ∥₁
    pullback = ProbeFreePullback.Over.exists f (A.Over.f L (β ∘∙ insert)) (λ _ → refl)

    commute : (g : F →∙ C.next) (r : C.projection ∘∙ g ≡ β ∘∙ p)
      (y : F₀ →∙ F) → p ∘∙ y ≡ insert ∘∙ p₀ →
      C.projection ∘∙ (g ∘∙ y) ≡ (β ∘∙ insert) ∘∙ p₀
    commute g r y e = paste p C.projection p₀ insert g y β r e

  k : L →∙ fiber∙ D.low
  k = MarkedLoopAxis.On.k a D.low L (x ∘∙ insert) (v ∘∙ insert) (w ∘∙ insert)
  j₀ : L →∙ X₃
  j₀ = MarkedLoopAxis.On.j a D.low L (x ∘∙ insert) (v ∘∙ insert) (w ∘∙ insert)
  private
    abstract
      project : proj D.low ∘∙ k ≡ j₀
      project = MarkedLoopAxis.On.projects a D.low L (x ∘∙ insert) (v ∘∙ insert) (w ∘∙ insert)
      base : C.p ∘∙ β ≡ j
      base = ΣPathP (refl , sym (rUnit (snd j)))
  abstract
    base₀ : C.p ∘∙ (β ∘∙ insert) ≡ j₀
    base₀ = sym (∘∙-assoc C.p β insert) ∙ cong (_∘∙ insert) base ∙ specializes
    marked : (g : F₀ →∙ C.next) → C.projection ∘∙ g ≡ (β ∘∙ insert) ∘∙ p₀ →
      D.cut ∘∙ g ≡ k ∘∙ p₀
    marked g e = D.mono connected (D.cut ∘∙ g) (k ∘∙ p₀)
      (paste-cut C.projection (proj D.low) p₀ (β ∘∙ insert) D.cut g C.p k j₀ D.reads e base₀ project)
