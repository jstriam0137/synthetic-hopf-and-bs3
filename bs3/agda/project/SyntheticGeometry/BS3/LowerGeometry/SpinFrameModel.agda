{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SpinFrameModel where

-- A chosen integral component and its produced antipodal norm identify
-- the intrinsic frame total with the Hopf family over the doubling
-- kernel.  The final actual octahedral specialization supplies all of
-- these data from its native chamber chart and signed cancellation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
open import Cubical.Homotopy.Connected
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Functions.Fibration as Fib
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; 0ₖ; lUnitₖ)
import SyntheticGeometry.MapComponent as MC
import SyntheticGeometry.BS3.AxisFrames as Intrinsic
import SyntheticGeometry.BS3.FrameOrientation as O
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
open import SyntheticGeometry.BS3.Cellular.FiberCoordinates using (coordinate-fiber)

norm-path-at-zero : (u v : K.K) → u ≡ K.point
  → (u +ₖ v ≡ K.point) ≃ (u ≡ v)
norm-path-at-zero u v p = J
  (λ u _ → (v : K.K) → (u +ₖ v ≡ K.point) ≃ (u ≡ v))
  (λ v → compEquiv (compPathlEquiv (sym (lUnitₖ 2 v))) (isoToEquiv symIso))
  (sym p) v

module Sphere (V : Type₀) (anti : V → V) (connected : isConnected 3 V)
  (degree : Tr.∥ (V → K.K) ∥ 2)
  (charts : PT.∥ Σ[ e ∈ V ≃ S₊ 2 ] degree ≡ Tr.∣ Tr.∣_∣ₕ ∘ e .fst ∣ₕ ∥₁) where

  zero : V → K.K
  zero _ = K.point
  norm : (V → K.K) → V → K.K
  norm f x = f x +ₖ f (anti x)

  module Data (norm-component : Tr.map norm degree ≡ Tr.∣ zero ∣ₕ) where
    module Values = MC.Evaluation V K.K connected K.K-connected K.K-level degree
      using (Classes; anchor-evaluation)
    module Norms = MC.Evaluation V K.K connected K.K-connected K.K-level Tr.∣ zero ∣ₕ
      using (Classes; anchor-evaluation)
    module Degree = O.FromDegree V anti degree charts using (degree-equivalence)
    module Frame = Intrinsic.Intrinsic anti using (Direction; Frames)

    Classes = Values.Classes

    value-at : (x : V) → Classes → K.K
    value-at x f = f .fst x
    norm-at : (x : V) → Norms.Classes → K.K
    norm-at x f = f .fst x
    class-extension : Classes → Tr.∥ V ∥ 4 → K.K
    class-extension f = Tr.rec K.K-level (f .fst)
    abstract
      value-is-equiv : (x : V) → isEquiv (value-at x)
      value-is-equiv x = Values.anchor-evaluation x .snd
      norm-is-equiv : (x : V) → isEquiv (norm-at x)
      norm-is-equiv x = Norms.anchor-evaluation x .snd
      extension-is-equiv : (f : Classes) → isEquiv (class-extension f)
      extension-is-equiv f = Degree.degree-equivalence f .snd
    value-chart : (x : V) → Classes ≃ K.K
    value-chart x = value-at x , value-is-equiv x
    norm-chart : (x : V) → Norms.Classes ≃ K.K
    norm-chart x = norm-at x , norm-is-equiv x
    degree-chart : (f : Classes) → Tr.∥ V ∥ 4 ≃ K.K
    degree-chart f = class-extension f , extension-is-equiv f

    Lifts : Type₀
    Lifts = Σ[ f ∈ Classes ] norm (f .fst) ≡ zero

    norm-map : Classes → Norms.Classes
    norm-map f = norm (f .fst) , cong (Tr.map norm) (f .snd) ∙ norm-component
    zero-class : Norms.Classes
    zero-class = zero , refl

    lift-fibre : Lifts ≃ fiber norm-map zero-class
    lift-fibre = Σ-cong-equiv-snd λ f → Σ≡PropEquiv (λ _ → Tr.isOfHLevelTrunc 2 _ _)

    abstract
      lifts-kernel-at : (x : V) → anti x ≡ x → Lifts ≃ K.Kernel
      lifts-kernel-at x return = compEquiv lift-fibre
        (coordinate-fiber norm-map K.double (value-chart x) (norm-chart x)
          (λ f → cong (f .fst x +ₖ_) (cong (f .fst) return)) zero-class)

    abstract
      lifts-kernel : PT.∥ Lifts ≃ K.Kernel ∥₁
      lifts-kernel = PT.rec PT.squash₁
        (λ { (e , _) → let x = invEq e north in
          Tr.rec PT.squash₁ (λ p → PT.∣ lifts-kernel-at x p ∣₁)
            (isConnectedPath 1 (isConnectedSubtr 2 1 connected) (anti x) x .fst) }) charts

    abstract
      lifts-groupoid : isGroupoid Lifts
      lifts-groupoid = PT.rec isPropIsGroupoid
        (λ e → isOfHLevelRespectEquiv 3 (invEquiv e) K.kernel-is-groupoid) lifts-kernel

    abstract
      lifts-loops : (s : Lifts) → PT.∥ (s ≡ s) ≃ Bool ∥₁
      lifts-loops s = PT.rec PT.squash₁
        (λ e → PT.map (compEquiv (congEquiv {x = s} {y = s} e))
          (K.kernel-loops-at (e .fst s))) lifts-kernel

    Hopf : Lifts → Type₀
    Hopf s = fiber (s .fst .fst) K.point
    Total : Type₀
    Total = Σ Lifts Hopf

    abstract
      norm-at-anchor : (x : V) (f : Classes) → f .fst x ≡ K.point
        → (norm (f .fst) ≡ zero) ≃ Frame.Direction x
      norm-at-anchor x f p = compEquiv
        {A = norm (f .fst) ≡ zero}
        {B = norm-map f ≡ zero-class}
        {C = Frame.Direction x}
        (Σ≡PropEquiv {A = V → K.K}
          {B = λ g → Tr.∣ g ∣ₕ ≡ Tr.∣ zero ∣ₕ}
          (λ _ → Tr.isOfHLevelTrunc 2 _ _)
          {u = norm-map f} {v = zero-class})
        (compEquiv {A = norm-map f ≡ zero-class}
          {B = norm (f .fst) x ≡ K.point} {C = Frame.Direction x}
          (congEquiv {x = norm-map f} {y = zero-class} (norm-chart x))
          (compEquiv {A = norm (f .fst) x ≡ K.point}
            {B = f .fst x ≡ f .fst (anti x)} {C = Frame.Direction x}
            (norm-path-at-zero (f .fst x) (f .fst (anti x)) p)
            (invEquiv (congEquiv {x = Tr.∣ x ∣ₕ} {y = Tr.∣ anti x ∣ₕ}
              (degree-chart f)))))

    Reordered : Type₀
    Reordered = Σ[ x ∈ V ] Σ[ f ∈ fiber (value-chart x .fst) K.point ]
      norm (f .fst .fst) ≡ zero
    reorder : Iso Total Reordered
    Iso.fun reorder ((f , h) , (x , p)) = x , (f , p) , h
    Iso.inv reorder (x , (f , p) , h) = (f , h) , x , p
    Iso.sec reorder _ = refl
    Iso.ret reorder _ = refl

    abstract
      frames-equivalence : Total ≃ Frame.Frames
      frames-equivalence = compEquiv (isoToEquiv reorder)
        (Σ-cong-equiv-snd λ x → compEquiv
          (Σ-cong-equiv-snd λ f → norm-at-anchor x (f .fst) (f .snd))
          (Σ-contractFst (value-chart x .snd .equiv-proof K.point)))

    abstract
      hopf-spheres : (s : Lifts) → PT.∥ Hopf s ≃ S₊ 3 ∥₁
      hopf-spheres s = PT.rec PT.squash₁
        (λ { (e , q) → Tr.rec PT.squash₁
          (λ p → PT.∣ compEquiv
            (coordinate-fiber (s .fst .fst) Tr.∣_∣ₕ e (idEquiv K.K) (funExt⁻ p) K.point)
            (Intrinsic.sphere-connected-cover .fst) ∣₁)
          (Iso.fun (Tr.PathIdTruncIso 1) (s .fst .snd ∙ q)) }) charts

    abstract
      projection-connected : isConnectedFun 4 (fst {B = Hopf})
      projection-connected s = isConnectedRetractFromIso 4 (equivToIso (Fib.fiberEquiv Hopf s))
        (PT.rec isPropIsContr
          (λ e → isConnectedRetractFromIso 4 (equivToIso e) (sphereConnected 3))
          (hopf-spheres s))

    abstract
      frames-two-type-is-groupoid : isGroupoid (Tr.∥ Frame.Frames ∥ 4)
      frames-two-type-is-groupoid = isOfHLevelRespectEquiv 3
        (isoToEquiv (Tr.mapCompIso {n = 4} (equivToIso frames-equivalence)))
        (isOfHLevelRespectEquiv 3
          (invEquiv (isoToEquiv (connectedTruncIso 4 fst projection-connected)))
          (isOfHLevelRespectEquiv 3
            (invEquiv (Tr.truncIdempotent≃ 4 (isOfHLevelSuc 3 lifts-groupoid))) lifts-groupoid))
