{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsDoubleReadout where

-- Read a doubled lift in the next Adams layer. Terms other than
-- Sq¹ may occur in the differential, provided they vanish on every
-- map of the two-cell Moore space into the observation product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout using (cofib∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.SphericalInitialLifts as Sphere
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Layer
import StemThree.MooreSquareReadout as Moore
open import AdamsStage using (Spots; module State)
open import SteenrodChains using (Profile)
open import FreeSteenrodLayer using () renaming (module Layer to Basis)
import SuspensionDoubling as Double
open import SteenrodOnClasses using (first)
import FirstSquare as One

module Component (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module A = State P b X o using (module E; module S)
  abstract
    reads : (i : A.E.Idx) → coHomFun∙ (suc (A.E.m i)) A.S.q (A.E.fundamental (fst i)) ≡ ST.∣ o i ∣₂
    reads i = cong (coHomFun∙ (suc (A.E.m i)) A.S.q) (A.E.reads i)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)

module At (k : ℕ) where
  n = 2 + k
  S = S₊∙ n
  twice = Sphere.Initial.twice k
  C = cofib∙ (fst twice)
  Reads : {X : Pointed₀} → S →∙ X → coHomRed n ℤ/2 X → Type
  Reads y a = ¬ (coHomFun∙ n y a ≡ 0ₕ∙ n)

  module Test {X L : Pointed₀} (q : X →∙ L)
    (a : coHomRed n ℤ/2 L) (b : coHomRed n ℤ/2 (fiber∙ q)) (db : coHomRed (suc n) ℤ/2 L) where
    p : fiber∙ q →∙ X
    p = fst , refl
    module E = Layer.Evaluation.E q
    module D = LES.Sequence p ℤ/2 n
    module B = Exact.Functor ℤ/2 n
    module H = Exact.Functor ℤ/2 (suc n)
    Boundary : Type
    Boundary = coHomFun∙ (suc n) E.evaluation db ≡ fst D.connecting b
    Restriction : Type
    Restriction = (z : C →∙ L) → coHomFun∙ (suc n) z db ≡ fst (first {C} n) (coHomFun∙ n z a)

    module Lifted (u : S →∙ X) (v : S →∙ fiber∙ q) (square : p ∘∙ v ≡ u ∘∙ twice) where
      private
        module M = Moore.At k p u v square using (module S; detects-pulled; output-path)
        eval = E.evaluation ∘∙ M.S.map
        h = coHomFun∙ n E.evaluation a

        pulled : Boundary → Restriction →
          coHomFun∙ (suc n) M.S.map (fst D.connecting b) ≡ fst (first {C} n) (coHomFun∙ n M.S.map h)
        pulled bound condition = cong (coHomFun∙ (suc n) M.S.map) (sym bound)
          ∙ H.compose M.S.map E.evaluation db ∙ condition eval
          ∙ cong (fst (first {C} n)) (sym (B.compose M.S.map E.evaluation a))

      abstract
        detects : Boundary → Restriction → Reads u (coHomFun∙ n q a) → Reads v b
        detects bound condition nz = M.detects-pulled h b
          (sym (substCommSlice
              (λ d → coHomRed d ℤ/2 E.layer) (λ d → coHomRed d ℤ/2 C)
              (λ d → coHomFun∙ d M.S.map) M.output-path (fst D.connecting b))
            ∙ cong (subst (λ d → coHomRed d ℤ/2 C) M.output-path) (pulled bound condition)
            ∙ One.standard n M.output-path (coHomFun∙ n M.S.map h))
          (λ z → nz (cong (coHomFun∙ n u) (sym (B.compose D.C.quotient E.evaluation a
            ∙ B.homotopy (E.evaluation ∘∙ D.C.quotient) q (λ _ → refl) a)) ∙ z))

  module Along (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) (u : S →∙ X) where
    private
      module L = Basis P b
      module A = Lift.Coordinates {L = L.coordinates} o (u ∘∙ twice) using (LiftData; merely-lift)
      module D = Double.At (S₊∙ (suc k)) using (module Binary)

    abstract
      double : T.∥ A.LiftData ∥₁
      double = A.merely-lift (λ i →
        cong ST.∣_∣₂ (sym (∘∙-assoc (o i) u twice))
          ∙ D.Binary.zero-mod-two (L.m i) ST.∣ o i ∘∙ u ∣₂)

  Hit : (X : Pointed₀) → coHomRed n ℤ/2 X → Type
  Hit X a = T.∥ Σ[ u ∈ (S →∙ X) ] Reads u a ∥₁

  module Move (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X)
    (a : coHomRed n ℤ/2 (Basis.L P b))
    (x : coHomRed n ℤ/2 X)
    (input : coHomFun∙ n (State.S.q P b X o) a ≡ x)
    (y : coHomRed n ℤ/2 (State.S.next P b X o))
    (dy : coHomRed (suc n) ℤ/2 (Basis.L P b)) where
    module A = State.S P b X o using (next; projection; q)
    module D = Test A.q a y dy

    abstract
      run : D.Boundary → D.Restriction → Hit X x → Hit A.next y
      run bd r = T.rec T.squash₁ λ u →
        T.map (λ z → fst z , D.Lifted.detects (fst u) (fst z) (snd z) bd r
          (λ e → snd u (cong (coHomFun∙ n (fst u)) (sym input) ∙ e)))
          (Along.double P b X o (fst u))

      simple : D.Boundary → dy ≡ fst (first {Basis.L P b} n) a → Hit X x → Hit A.next y
      simple bd e = run bd λ t → cong (coHomFun∙ (suc n) t) e ∙ One.natural t n a
