{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarMovingIncomingBridge where

-- The common gauge can be chosen just for this comparison: recovering
-- both bridges removes it entirely. Thus simultaneous actual-to-equator
-- motion of the two reader calibrations leaves the bridge unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarOutgoingGaugeSolver as Outgoing
import SyntheticGeometry.BS3.Selected.ScalarOutgoingPasting as OutMove
import SyntheticGeometry.BS3.Selected.ScalarIncomingPasting as Incoming
import SyntheticGeometry.BS3.Selected.ScalarIncomingMovement as InMove
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Tail
import SyntheticGeometry.BS3.Selected.SharedIncomingGaugeBridge as Shared
import SyntheticGeometry.BS3.Selected.SharedIncomingGaugeRecovery as Recover
import SyntheticGeometry.BS3.Selected.ScalarReaderBridge as Scalar

module Reading {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b c d : X} {z : Y}
  (u : a ≡ b) (v : c ≡ d) (before : a ≡ c) (first : b ≡ d)
  (last₀ last₁ : g d ≡ z) (target : g c ≡ z)
  (source-out : refl ∙ first ≡ first ∙ refl)
  (source-in : u ∙ first ≡ before ∙ v)
  (motion : last₀ ≡ last₁)
  (calibration : cong g v ∙ (last₁ ∙ refl) ≡ target) where

  common = cong g first ∙ last₁
  raw₀ = cong g first ∙ last₀
  gauge₀ = cong (cong g first ∙_) motion ∙ refl
  out₀ = sym (lUnit last₀) ∙ motion
  out₁ = sym (lUnit last₁)
  in₀ = cong (λ q → cong g v ∙ (q ∙ refl)) motion ∙ calibration

  module O₀ = Outgoing.Pasting g first last₀ last₁ common source-out out₀ using (tail)
  module O₁ = Outgoing.Pasting g first last₁ last₁ common source-out out₁ using (tail)
  module I₀ = Incoming.Diagram g u v before first last₀ target common gauge₀ using (reader)
  module I₁ = Incoming.Diagram g u v before first last₁ target common refl using (reader)
  module T₀ = Tail.Diagram g u v before first last₀ target source-in (I₀.reader in₀) using (tail)
  module T₁ = Tail.Diagram g u v before first last₁ target source-in (I₁.reader calibration) using (tail)
  module B₀ = Shared.Reading.Gauge (cong g u) common raw₀ gauge₀ O₀.tail T₀.tail
    using (outgoing; incoming; bridge)
  module B₁ = Shared.Reading.Gauge (cong g u) common common refl O₁.tail T₁.tail
    using (outgoing; incoming; bridge)
  module R = Recover.Reading (cong g u) common using (recover; module Gauge)
  module Out = OutMove.Move g first last₀ last₁ common source-out motion refl using (comparison)
  module In = InMove.Move g u v before first last₀ last₁ target common
    source-in motion refl calibration using (comparison)

  comparison : B₀.bridge ≡ B₁.bridge
  comparison = sym (R.Gauge.exact raw₀ gauge₀ O₀.tail T₀.tail)
    ∙ cong₂ R.recover Out.comparison In.comparison
    ∙ R.Gauge.exact common refl O₁.tail T₁.tail

  module Reader = Scalar.Reading g u v before first last₀ last₁ target source-out source-in
    using (Out; In; bridge)

  opaque
    recalibrate : (outgoing : Reader.Out) (incoming : Reader.In)
      → outgoing ≡ out₀ → incoming ≡ in₀
      → Reader.bridge outgoing incoming ≡ B₁.bridge
    recalibrate outgoing incoming out-path in-path =
      cong₂ Reader.bridge out-path in-path ∙ comparison
