{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerDoubleLift where

-- Read a doubled lift while retaining its projection in homotopy.
-- Two consecutive steps give a marked representative above a
-- fourfold multiple, even when the lift is only merely available.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import BinaryTowerLES using (V; module Observation; module SphereDouble; module Op)
open import TowerImage using (Four)
open import SteenrodChains using (Profile; shift)
open import AdamsStage using (Spots)
open import FreeSteenrodLayer using (module Layer)
import AdamsDoubleReadout as Read
import CoordinateSection
open IsGroupHom

module At (k : ℕ) where
  module A = Read.At k using (S; Hit; Reads; module Test; module Along)
  open A using (S; Hit; Reads)
  n = 2 + k
  W : Pointed₀ → Group₀
  W = V (suc k)

  Step : {X Y : Pointed₀} → GroupHom (W Y) (W X) →
    coHomRed n ℤ/2 X → coHomRed n ℤ/2 Y → Type
  Step {X} {Y} p x y = (u : S →∙ X) → Reads u x →
    T.∥ Σ[ v ∈ (S →∙ Y) ] Reads v y × (fst p ST.∣ v ∣₂ ≡ Op.twice (W X) ST.∣ u ∣₂) ∥₁

  module Move (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X)
    (a : coHomRed n ℤ/2 (Layer.L P b))
    (x : coHomRed n ℤ/2 X)
    (input : coHomFun∙ n (Observation.S.q P b X o) a ≡ x) where
    module B = Observation P b X o using (Y; proj; module S; module F)
    module E = Exact.Functor ℤ/2 n

    abstract
      hit : isSurjective (B.F.A→B (suc k)) → Hit (Layer.L P b) a → Hit X x
      hit onto = T.rec T.squash₁ λ w → T.rec T.squash₁
        (λ t → ST.elim {B = λ z → fst (B.F.A→B (suc k)) z ≡ ST.∣ fst w ∣₂ → Hit X x}
          (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          (λ u p → T.∣ u , (λ e → snd w
            (sym (cong (coHomFun∙ n u) (sym input) ∙ E.compose u B.S.q a
              ∙ cong (ST.rec ST.squash₂ (λ d → coHomFun∙ n d a)) p) ∙ e)) ∣₁)
          (fst t) (snd t)) (onto ST.∣ fst w ∣₂)

    module Next (y : coHomRed n ℤ/2 B.Y) (dy : coHomRed (suc n) ℤ/2 (Layer.L P b)) where
      module D = A.Test B.S.q a y dy
      abstract
        step : D.Boundary → D.Restriction → Step {X} {B.Y} (B.proj (suc k)) x y
        step bd r u e = T.map (λ z → fst z ,
          D.Lifted.detects u (fst z) (snd z) bd r
            (λ t → e (cong (coHomFun∙ n u) (sym input) ∙ t)) ,
          cong ST.∣_∣₂ (snd z ∙ SphereDouble.double k u))
            (A.Along.double P b X o u)

  module Twice {X Y Z : Pointed₀} (p : GroupHom (W Y) (W X)) (q : GroupHom (W Z) (W Y))
    (x : coHomRed n ℤ/2 X) (y : coHomRed n ℤ/2 Y) (z : coHomRed n ℤ/2 Z)
    (s : Step {X} {Y} p x y) (t : Step {Y} {Z} q y z) where

    abstract
      marked : {G : Group₀} (f : GroupHom (W X) G) → Four f → Hit X x →
        T.∥ Σ[ v ∈ (S →∙ Z) ] Reads v z × isInKer (compGroupHom q (compGroupHom p f)) ST.∣ v ∣₂ ∥₁
      marked f h start = T.rec T.squash₁ (λ u → T.rec T.squash₁ (λ v → T.map
        (λ w → fst w , fst (snd w) , cong (fst f)
          (cong (fst p) (snd (snd w)) ∙ pres· (snd p) ST.∣ fst v ∣₂ ST.∣ fst v ∣₂
            ∙ cong (Op.twice (W X)) (snd (snd v))) ∙ h ST.∣ fst u ∣₂)
        (t (fst v) (fst (snd v)))) (s (fst u) (snd u))) start

-- A coordinate of a free layer is already marked by its fundamental
-- class. The degree is determined by the coordinate, so both detecting
-- that class and following a double use the same observation.
-- The layer starts in degree suc (suc b), with shift indexed by j.
module Coordinate (P : Profile) (b : ℕ) (X : Pointed₀)
    (o : Spots P (suc b) X) (j : Layer.Idx P (suc b)) where
  private
    k = b + shift P (fst j)
    module B = Observation P (suc b) X o using (Y; proj; module S; module F)
    module E = Layer P (suc b) using (L; fundamental)
    a = E.fundamental (fst j)
    x = ST.∣ o j ∣₂
    module M = At.Move k P (suc b) X o a x (Read.Component.reads P (suc b) X o j)
      using (hit; module Next)

  abstract
    hit : isSurjective (B.F.A→B (suc k)) → Read.At.Hit k X x
    hit h = M.hit h (CoordinateSection.At.hit P (suc b) j)

    step : (y : coHomRed (2 + k) ℤ/2 B.Y) (dy : coHomRed (3 + k) ℤ/2 E.L) →
      Read.At.Test.Boundary k B.S.q a y dy → Read.At.Test.Restriction k B.S.q a y dy →
      At.Step k {X} {B.Y} (B.proj (suc k)) x y
    step = M.Next.step
