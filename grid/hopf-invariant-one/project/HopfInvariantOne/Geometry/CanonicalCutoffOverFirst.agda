{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalCutoffOverFirst where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+ˡ)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteAdamsTowerNaturality as Natural
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.CanonicalCutoffRestriction as Restrict

private
  infixl 0 _>>=_
  _>>=_ : {A B : Type₀} → PT.∥ A ∥₁ → (A → PT.∥ B ∥₁) → PT.∥ B ∥₁
  x >>= f = PT.rec PT.squash₁ f x

module At (base w v : ℕ) (room : w ≤ base) (narrow : v ≤ w) where
  private
    small-room = ≤-trans narrow room
    module S = Stages.Window base w room using (Tower)
    module T = Stages.Window base v small-room using (Tower; Layer)
    module A = Sphere.Window.At base w room 5 using (first; X; module I; continuation)
    module B = Sphere.Window.At base v small-room 5 using (first; continuation)
    module K = Natural.Window base w room using (module Layer)
    bound : {h : ℕ} {X : Pointed₀} (l : T.Layer h X) → Natural.Below (T.Layer.L l) ((2 + (h + base)) + w)
    bound {h} l j = subst (_≤ ((2 + (h + base)) + w)) (T.Layer.degree l j)
      (≤-+ˡ {k = 2 + (h + base)} (≤-trans (T.Layer.within l j) narrow))
  Source = S.Tower 5 A.I.S.next
  Target = T.Tower 5 A.I.S.next
  module Given (s : Source) (t : Target) where
    module R = Restrict.At.Towers base w v room narrow (A.first , s) (B.first , t) (idfun∙ A.X) using (TowerMap; module On)
    private
      module M = R.TowerMap using (on₁; on₂; on₃; on₄; on₅; on₆; square₀; square₁; square₂; square₃; square₄; square₅)
      module S₆ = Real.SixLayerRealization (Six.Window.Selected.actual base w room (A.first , s))
      module T₆ = Real.SixLayerRealization (Six.Window.Selected.actual base v small-room (B.first , t))
    Fixed = Σ[ m ∈ R.TowerMap ] M.on₁ m ≡ idfun∙ A.I.S.next
    abstract
      choose : PT.∥ Fixed ∥₁
      choose =
        Lift.StageComparison.merely-comparison-step S₆.First.S₁.projection T₆.First.observations₁ (idfun∙ A.I.S.next)
          (K.Layer.kills (s .fst) _ (bound (t .fst))) >>= λ { (u₂ , q₁) →
        Lift.StageComparison.merely-comparison-step S₆.First.S₂.projection T₆.First.observations₂ u₂
          (K.Layer.kills (s .snd .fst) _ (bound (t .snd .fst))) >>= λ { (u₃ , q₂) →
        Lift.StageComparison.merely-comparison-step S₆.First.S₃.projection T₆.First.observations₃ u₃
          (K.Layer.kills (s .snd .snd .fst) _ (bound (t .snd .snd .fst))) >>= λ { (u₄ , q₃) →
        Lift.StageComparison.merely-comparison-step S₆.First.S₄.projection T₆.First.observations₄ u₄
          (K.Layer.kills (s .snd .snd .snd .fst) _ (bound (t .snd .snd .snd .fst))) >>= λ { (u₅ , q₄) →
        Lift.StageComparison.merely-comparison-step S₆.S₅.projection T₆.observations₅ u₅
          (K.Layer.kills (s .snd .snd .snd .snd .fst) _ (bound (t .snd .snd .snd .snd .fst))) >>= λ { (u₆ , q₅) →
        PT.∣ record { on₁ = idfun∙ A.I.S.next ; on₂ = u₂ ; on₃ = u₃ ; on₄ = u₄ ; on₅ = u₅ ; on₆ = u₆
          ; square₀ = ∘∙-idˡ A.I.S.projection ∙ sym (∘∙-idʳ A.I.S.projection)
          ; square₁ = q₁ ; square₂ = q₂ ; square₃ = q₃ ; square₄ = q₄ ; square₅ = q₅ } , refl ∣₁ } } } } }
  abstract
    target-over : (s : Source) → PT.∥ Σ[ t ∈ Target ] Given.Fixed s t ∥₁
    target-over s = B.continuation >>= λ t → PT.map (t ,_) (Given.choose s t)
