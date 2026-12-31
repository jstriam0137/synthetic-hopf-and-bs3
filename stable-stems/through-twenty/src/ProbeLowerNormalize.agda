{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerNormalize where

-- Existence of a reduced lift. First choose the fourth reference.
-- Next clear entry 2, and simultaneously choose a representative
-- in entry 3 and remove the clear part of entry 4.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import SuspendedProjectiveClass using (K)
open import ProbeWideMark using (W)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
open import ProbeRotationColumns using (M; entry)
import ProbeLowerRaw
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-natural)
import ProbeLowerRotation
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺Hom)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero)
import ProbeLowerTests as LT

private module ProbeLowerAdjust where
  -- Translate the freedom to add cohomology classes into actual
  -- rotations of a lift. Setting track 4 to the reference is always possible.
  import Cubical.HITs.SetTruncation as ST

  open import TowerProbeEquations using () renaming (module C to G₀)
  import ProbeShiftEarly
  import ProbeCupDifference
  import ProbeLowerSquare
  open IsGroupHom

  import Cubical.Data.Nat
  open import ProbeRotationColumns using (M; entry)
  open import ProbeContext using (U⁺)

  private
    abstract
      lift₀ : (n : Cubical.Data.Nat.ℕ) (u : LT.U n) → T.∥ Σ[ h ∈ (U⁺ →∙ K n) ] (∣ h ∣₂ ≡ u) ∥₁
      lift₀ n = ST.elim (λ _ → isProp→isSet T.squash₁) λ f → T.∣ f , refl ∣₁

  Rep : LT.U 52 → LT.U 53 → LT.U 54 → Type
  Rep x y z = Σ[ r ∈ (U⁺ →∙ M) ] (∣ entry 2 ∘∙ r ∣₂ ≡ x) × (∣ entry 3 ∘∙ r ∣₂ ≡ y) × (∣ entry 4 ∘∙ r ∣₂ ≡ z)
  abstract
    represent : (x : LT.U 52) (y : LT.U 53) (z : LT.U 54) → T.∥ Rep x y z ∥₁
    represent x y z = T.rec3 T.squash₁ (λ { (a , p) (b , q) (d , t) →
      T.∣ ((λ u → fst a u , fst b u , fst d u) , λ i → snd a i , snd b i , snd d i) ,
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl) ∙ p) ,
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl) ∙ q) ,
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl) ∙ t) ∣₁ })
      (lift₀ 52 x) (lift₀ 53 y) (lift₀ 54 z)

  module Over (tower : T₁₂) where
    open ProbeContext.Over tower using (X₃; o₃; Realization)

    open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
    open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
    open ProbeLowerComponent.Over tower using (base)
    open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

    open ProbeLowerRaw.Over tower using (Raw)
    open ProbeLowerRotation.Over tower using (shift; First; Second; apply)
    open ProbeLowerMeasurements.Over tower using (Comparison; module A; module T₂; module T₃; module T₄;
      module D₂; module D₃; module D₄; a₂; a₃; a₄; v₂; v₃; v₄; reference; Good)
    private module E = ProbeShiftEarly.Over X₃ o₃ using (adjust)
    abstract
      first-zero : (r : U⁺ →∙ M) (x : LT.U 52) → ∣ entry 2 ∘∙ r ∣₂ ≡ x → SqRed⁺ 52 1 x ≡ 0ₕ∙ 53 → First r
      first-zero r x p h = SqRed⁺-natural 52 1 r ∣ entry 2 ∣₂ ∙ cong (SqRed⁺ 52 1) p ∙ h
      second-zero : (r : U⁺ →∙ M) (x : LT.U 53) → ∣ entry 3 ∘∙ r ∣₂ ≡ x → SqRed⁺ 53 2 x ≡ 0ₕ∙ 55 → Second r
      second-zero r x p h = SqRed⁺-natural 53 2 r ∣ entry 3 ∣₂ ∙ cong (SqRed⁺ 53 2) p ∙ h

      effect₂ : (a : Input) (r : U⁺ →∙ M) →
        D₂.On.difference U⁺ (a₂ a) (a₂ (shift a r)) ≡ ∣ entry 2 ∘∙ r ∣₂
      effect₂ a r = ProbeCupDifference.At-degree.On.adjust 51 U⁺ (a₂ a) (entry 2 ∘∙ r)
      read₂ : (p : Comparison) (a : Input) (r : U⁺ →∙ M) (x : LT.A 52) →
        ∣ entry 2 ∘∙ r ∣₂ ≡ LT.L 52 x → v₂ p (shift a r) ≡ v₂ p a +ₕ∙ LT.S 52 x
      read₂ p a r x e = T₂.adjust p (a₂ a) (a₂ (shift a r))
        ∙ cong (v₂ p a +ₕ∙_) (cong (LT.R 52) (effect₂ a r ∙ e) ∙ LT.along 52 x)

      effect₃ : (a : Input) (r : U⁺ →∙ M) →
        D₃.On.difference U⁺ (a₃ a) (a₃ (shift a r)) ≡ ∣ entry 3 ∘∙ r ∣₂
      effect₃ a r = ProbeCupDifference.At-degree.On.adjust 52 U⁺ (a₃ a) (entry 3 ∘∙ r)
      read₃ : (p : Comparison) (a : Input) (r : U⁺ →∙ M) (x : LT.A 53) →
        ∣ entry 3 ∘∙ r ∣₂ ≡ LT.L 53 x → v₃ p (shift a r) ≡ v₃ p a +ₕ∙ LT.S 53 x
      read₃ p a r x e = T₃.adjust p (a₃ a) (a₃ (shift a r))
        ∙ cong (v₃ p a +ₕ∙_) (cong (LT.R 53) (effect₃ a r ∙ e) ∙ LT.along 53 x)

      effect₄ : (a : Input) (r : U⁺ →∙ M) →
        D₄.On.difference U⁺ (a₄ a) (a₄ (shift a r)) ≡ ∣ entry 4 ∘∙ r ∣₂
      effect₄ a r = ProbeCupDifference.At-degree.On.adjust 53 U⁺ (a₄ a) (entry 4 ∘∙ r)
      read₄ : (p : Comparison) (a : Input) (r : U⁺ →∙ M) (x : LT.A 54) →
        ∣ entry 4 ∘∙ r ∣₂ ≡ LT.L 54 x → v₄ p (shift a r) ≡ v₄ p a +ₕ∙ LT.S 54 x
      read₄ p a r x e = T₄.adjust p (a₄ a) (a₄ (shift a r))
        ∙ cong (v₄ p a +ₕ∙_) (cong (LT.R 54) (effect₄ a r ∙ e) ∙ LT.along 54 x)

    module Fix (v : Realization) (a : Input) (raw : Raw v a) (ref : A.Data) where
      b : Input
      b u = a₂ a u , a₃ a u , A.path ref u
      private
        y : (u : typ U⁺) → Σ[ z ∈ typ (K 54) ] (a₄ a u ∙ sym (cup-loop 54 z) ≡ a₄ b u)
        y u = E.adjust 54 (a₄ a u) (a₄ b u)
        t : typ U⁺ → typ M
        t u = pt (K 52) , pt (K 53) , fst (y u)
        abstract
          aux : (e : t (pt U⁺) ≡ pt M) → Raw v b
          aux e = subst (Raw v) path (apply v a r low mid raw)
            where
            r : U⁺ →∙ M
            r = t , e
            low : First r
            low = first-zero r (0ₕ∙ 52) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl))
              (pres1 (snd (SqRed⁺Hom {A = U⁺} 52 1)))
            mid : Second r
            mid = second-zero r (0ₕ∙ 53) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))
              (pres1 (snd (SqRed⁺Hom {A = U⁺} 53 2)))
            path : shift a r ≡ b
            path i u =
              (cong (λ h → a₂ a u ∙ sym h) (cup-loop-zero 52) ∙ sym (rUnit (a₂ a u))) i ,
              (cong (λ h → a₃ a u ∙ sym h) (cup-loop-zero 53) ∙ sym (rUnit (a₃ a u))) i ,
              snd (y u) i
      abstract
        obtain : T.∥ Raw v b ∥₁
        obtain = T.map aux (ProbeLowerSquare.point {X = U⁺} t)

open import TowerProbeEquations using () renaming (module C to G₀)
import ProbeLowerVanishing
import EMTrackClass
import ProbeLowerComplement as Split
open IsGroupHom

import ProbeLowerReadings as Read
import ProbeLowerChoice as Final
import ProbeLowerForms as Forms
import ProbeR43NormalForm as R43
import ProbeSecondTest
import ProbeLowerVanishing
import ProbeEarlyPair
open import ProbeRotationColumns using (expression)
open import AdamsTerms using (module At)
open import ProbeContext using (module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  open ProbeLowerRaw.Over tower using (Raw)
  open ProbeLowerRotation.Over tower using (shift; First; Second; apply)
  open ProbeLowerMeasurements.Over tower using (Comparison; module A; module T₂; module T₃; module T₄;
    module D₂; module D₃; module D₄; a₂; a₃; a₄; v₂; v₃; v₄; reference; Good)
  open ProbeEarlyPair.Over tower using (Reach)
  open Final.Over tower using (at; Point)
  open ProbeLowerAdjust.Over tower using (effect₄; first-zero; second-zero; read₂; read₃; read₄; module Fix)
  Prepared : Realization → Comparison → Input → Type
  Prepared v p a = Raw v a × Good p a

  module At-input (a : Input) (p : Comparison) (e : Point p a) (ok : Read.Fits (at p a , e)) where
    u : W →∙ M
    u = at p a , e
    private
      abstract
        col₂ : v₂ p a ≡ ∣ entry 2 ∘∙ u ∣₂
        col₂ = sym (T₂.point p (a₂ a)) ∙ EMTrackClass.At.pointed ℤ/2 51 W (entry 2 ∘∙ u)
        col₃ : v₃ p a ≡ ∣ entry 3 ∘∙ u ∣₂
        col₃ = sym (T₃.point p (a₃ a)) ∙ EMTrackClass.At.pointed ℤ/2 52 W (entry 3 ∘∙ u)
        col₄ : v₄ p a ≡ ∣ entry 4 ∘∙ u ∣₂
        col₄ = sym (T₄.point p (a₄ a)) ∙ EMTrackClass.At.pointed ℤ/2 53 W (entry 4 ∘∙ u)
        high : expression {W} (v₃ p a) (v₄ p a) ≡ 0ₕ∙ 60
        high = cong₂ (expression {W}) col₃ col₄
          ∙ sym (ProbeLowerVanishing.natural u ∣ entry 3 ∣₂ ∣ entry 4 ∣₂) ∙ snd (snd ok)
    abstract
      closed : SqRed⁺ 52 1 (v₂ p a) ≡ 0ₕ∙ 53
      closed = cong (SqRed⁺ 52 1) col₂ ∙ fst ok
      adjustment : Forms.Adjustment (v₃ p a) (v₄ p a)
      adjustment = Forms.adjust (v₃ p a) (v₄ p a) (R43.canonical (v₃ p a) (v₄ p a) high)

  module Work (v : Realization) (a : Input) (p : Comparison) (raw : Raw v a) (ref : A.Admissible (a₄ a)) where
    Goal = Σ[ b ∈ Input ] Prepared v p b
    module With (x : LT.A 52) (y : LT.A 53) (z : LT.A 54)
      (source : LT.S 52 x ≡ v₂ p a) (closed : SqRed⁺ 52 1 (v₂ p a) ≡ 0ₕ∙ 53)
      (small : Split.Small y) (clear : Split.Clear z)
      (red : Forms.Reduced (v₃ p a +ₕ∙ LT.S 53 y) (v₄ p a +ₕ∙ LT.S 54 z)) where
      abstract
        use : ProbeLowerAdjust.Rep (LT.L 52 x) (LT.L 53 y) (LT.L 54 z) → Goal
        use (r , i , j , k₀) = shift a r , apply v a r low mid raw , admit , clear₂ , reduced
          where
          low : First r
          low = first-zero r (LT.L 52 x) i (LT.silent x (v₂ p a) source closed)
          mid : Second r
          mid = second-zero r (LT.L 53 y) j (sym (SqRed⁺-natural 53 2 Reading.project y) ∙ small)
          admit : A.Admissible (a₄ (shift a r))
          admit = A.adjust (a₄ a) (a₄ (shift a r)) ref (z , clear , sym (effect₄ a r ∙ k₀))
          clear₂ : v₂ p (shift a r) ≡ 0ₕ∙ 52
          clear₂ = read₂ p a r x i ∙ cong (v₂ p a +ₕ∙_) source ∙ At.red-two W 52 (v₂ p a)
          reduced : Forms.Reduced (v₃ p (shift a r)) (v₄ p (shift a r))
          reduced = subst2 Forms.Reduced (sym (read₃ p a r y j)) (sym (read₄ p a r z k₀)) red
    abstract
      finish : SqRed⁺ 52 1 (v₂ p a) ≡ 0ₕ∙ 53 → Forms.Adjustment (v₃ p a) (v₄ p a) → T.∥ Goal ∥₁
      finish h (y , z , s , t , r) = T.rec T.squash₁ step (ProbeSecondTest.from-source (v₂ p a))
        where
        step : (Σ[ x ∈ LT.A 52 ] (LT.S 52 x ≡ v₂ p a)) → T.∥ Goal ∥₁
        step (x , f) = T.map (With.use x y z f h s t r)
          (ProbeLowerAdjust.represent (LT.L 52 x) (LT.L 53 y) (LT.L 54 z))

      prepare : Reach → T.∥ Goal ∥₁
      prepare reach = T.rec T.squash₁ step (Read.Over.For.obtain tower reach v a raw p)
        where
        step : (Σ[ e ∈ Point p a ] Read.Fits (at p a , e)) → T.∥ Goal ∥₁
        step (e , ok) = finish (At-input.closed a p e ok) (At-input.adjustment a p e ok)

  abstract
    normalize : Reach → (v : Realization) (p : Comparison) (a : Input) → Raw v a →
      T.∥ Σ[ b ∈ Input ] Prepared v p b ∥₁
    normalize reach v p a raw = T.rec T.squash₁ step reference
      where
      step : A.Data → T.∥ Σ[ b ∈ Input ] Prepared v p b ∥₁
      step h = T.rec T.squash₁ finish (Fix.obtain v a raw h)
        where
        finish : Raw v (Fix.b v a raw h) → T.∥ Σ[ b ∈ Input ] Prepared v p b ∥₁
        finish r = Work.prepare v (Fix.b v a raw h) p r (A.begin h) reach
