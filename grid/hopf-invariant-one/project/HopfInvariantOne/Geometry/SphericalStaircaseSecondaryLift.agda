{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Susp.Properties using (fromSusp→toΩ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Serre.RelativeProductBoundaryDifference using (inverse-adjoint-post)
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join
import HopfInvariantOne.Geometry.ProjectedRelativeProductArms as Arms
import HopfInvariantOne.Geometry.GeometricArmDifference as Diff
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Smash
import HopfInvariantOne.Geometry.LoopMappingPairing as Pair
import HopfInvariantOne.Geometry.LongIntervalSecondary as Long
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.CanonicalLoopLES as LES
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as Shifted
import HopfInvariantOne.Geometry.EqualStepLayerClass as Equal

module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B)
  (tower : TowerSix ℓ-zero) where
  private
    module J = Join.Construction X Y f g using (module N; actual; actual-adjoint-comparison)
    module U = TowerSix tower
    high = U.i₃ ∘∙ U.i₄
  module Corner (middle : J.N.P →∙ U.X₃) (top : J.N.Kar →∙ U.X₅)
    (corner : middle ∘∙ J.N.k ≡ high ∘∙ top)
    (connected : isConnected 3 (typ (fiber∙ high))) (hom : isHomogeneous (fiber∙ U.i₃)) where
    private
      module H = Diff.At J.N.k J.N.u J.N.left-null J.N.right-null high middle top corner connected
      projected = middle ∘∙ J.actual
      adj = fromSusp→toΩ {A = J.N.T} projected
      modeled = Ω→ middle ∘∙ J.N.comparison
      same : adj ≡ modeled
      same = inverse-adjoint-post {X = J.N.T} J.actual middle ∙ cong (Ω→ middle ∘∙_) J.actual-adjoint-comparison
    module Mixed = Arms.At.Along X Y f g H.H.on-fiber (F.pre-fiber U.i₃ U.i₄) hom using (left-mixed; right-mixed; module On)
    module On (p q : ℕ) (x : πAb p J.N.F .fst) (y : πAb q J.N.G .fst) where
      n = suc (p + q)
      b = suc n
      a = suc b
      private
        module P = Long.At tower n using (module W; module P; shorten-high; target-cycle)
        module E = P.P
        module B = Smash.Universal J.N.F J.N.G p q using (universal; evaluates)
        z = B.universal x y
        module V = H.On b z using (l; r; difference)
        module G = AbGroupStr (πAb b (fiber∙ high) .snd)
        shift = homotopy-loop-shift-one b U.X₃
        value = πAbMap b modeled .fst z
      representative : πAb a U.X₃ .fst
      representative = Pair.Suspended.pairing p q projected x y
      left = P.target-cycle V.l
      right = P.target-cycle V.r
      private module A = Mixed.On p q x y using (x₀; y₀; left-evaluation; right-evaluation)
      left-mixed : left .fst ≡ Smash.Smash.pairing p q Mixed.left-mixed A.x₀ y
      left-mixed = A.left-evaluation
      right-mixed : right .fst ≡ Smash.Smash.pairing p q Mixed.right-mixed x A.y₀
      right-mixed = A.right-evaluation
      private
        evaluation : representative ≡ shift .fst .fst value
        evaluation = cong (shift .fst .fst) (sym (B.evaluates adj x y) ∙ cong (λ m → πAbMap b m .fst z) same)
        layer-value : E.layer-cycle representative .fst ≡ P.shorten-high .fst (πAbMap b H.edge .fst z)
        layer-value = cong (λ t → πAbMap b (F.boundary U.i₃) .fst t)
            (cong (Cubical.Foundations.Equiv.invEq (shift .fst)) evaluation ∙ retEq (shift .fst) value)
          ∙ sym (map-compose-path b (F.pre-fiber U.i₃ U.i₄) (F.boundary high) (F.boundary U.i₃)
            (→∙Homogeneous≡ hom (funExt (F.pre-boundary-point U.i₃ U.i₄))) value)
          ∙ cong (P.shorten-high .fst) (sym (map-compose b (F.boundary high) modeled z))
        class-value : E.TH.class (E.layer-cycle representative) ≡ (E.TH.Hg.- E.TH.class left) E.TH.Hg.+ E.TH.class right
        class-value = cong E.TH.class (E.TH.cycle≡ {x = E.layer-cycle representative} {y = (E.TH.Zg.- left) E.TH.Zg.+ right}
          (layer-value ∙ cong (P.shorten-high .fst) V.difference
            ∙ IsGroupHom.pres· (P.shorten-high .snd) (G.- V.l) V.r
            ∙ cong (λ l → l E.TH.Mg.+ (right .fst)) (IsGroupHom.presinv (P.shorten-high .snd) V.l)))
          ∙ IsGroupHom.pres· (E.TH.classHom .snd) (E.TH.Zg.- left) right
          ∙ cong (λ l → l E.TH.Hg.+ E.TH.class right) (IsGroupHom.presinv (E.TH.classHom .snd) left)
      Readout = (E.TH.Hg.- E.TH.class left) E.TH.Hg.+ E.TH.class right
      -- For a specified E2 cycle, only its absolute lift need be tested.
      computes : (t : E.SH.Cycles .fst) → πAbMap a U.i₂ .fst representative ≡ πAbMap a (F.projection U.i₁) .fst (t .fst)
        → P.W.geometric-d₂ .fst (E.SH.class t) ≡ Readout
      computes t e = E.d2-compute t representative e ∙ class-value
      -- For existence of some actual E2 antecedent it suffices to test
      -- the one absolute null in the initial stage; the literal LES
      -- produces the required short relative class and its lift square.
      private z₂ = πAbMap a U.i₂ .fst representative
      antecedent : isInKer (πAbMap a U.i₁) z₂ → PT.∥ Σ[ t ∈ E.SH.Cycles .fst ] P.W.geometric-d₂ .fst (E.SH.class t) ≡ Readout ∥₁
      antecedent killed = PT.map (λ { (u , e) → let t = E.cycle-from-lift u representative (sym e)
        in t , computes t (sym e) }) (LES.Sequence.kernel-forward U.i₁ a z₂ killed)

      module Modulo (t : E.SH.Cycles .fst) where
        private
          module C = AbGroupStr (πAb a U.X₃ .snd)
          module B₂ = AbGroupStr (πAb a U.X₂ .snd)
          stage = πAbMap a U.i₂
          previous = πAbMap a U.i₃
          layer = Shifted.Sequence.boundary U.i₃ b
        Correct = PT.∥ Σ[ v ∈ πAb a U.X₄ .fst ]
          (z₂ B₂.+ πAbMap a (U.i₂ ∘∙ U.i₃) .fst v) ≡ πAbMap a (F.projection U.i₁) .fst (t .fst) ∥₁
        private
          one : (v : πAb a U.X₄ .fst)
            → (z₂ B₂.+ πAbMap a (U.i₂ ∘∙ U.i₃) .fst v) ≡ πAbMap a (F.projection U.i₁) .fst (t .fst)
            → P.W.geometric-d₂ .fst (E.SH.class t) ≡ Readout
          one v equal = E.d2-compute t adjusted lifted ∙ cong E.TH.class (E.TH.cycle≡
            {x = E.layer-cycle adjusted} {y = E.layer-cycle representative} invariant) ∙ class-value
            where
            adjusted = representative C.+ previous .fst v
            lifted = IsGroupHom.pres· (stage .snd) representative (previous .fst v)
              ∙ cong (z₂ B₂.+_) (sym (map-compose a U.i₂ U.i₃ v)) ∙ equal
            invariant = IsGroupHom.pres· (layer .snd) representative (previous .fst v)
              ∙ cong (E.TH.Mg._+_ (layer .fst representative)) (Shifted.Sequence.boundary-forward-zero U.i₃ b v)
              ∙ E.TH.Mg.+IdR (layer .fst representative)
        computes-modulo : Correct → P.W.geometric-d₂ .fst (E.SH.class t) ≡ Readout
        computes-modulo = PT.rec (E.TH.Hg.is-set _ _) (λ z → one (z .fst) (z .snd))

      -- The adjacent-product case only needs the arm sum to vanish.
      -- A lift at the next filtration level supplies this directly.
      zero-on-later-image : isInIm (πAbMap a (U.i₂ ∘∙ U.i₃)) z₂ → Readout ≡ E.TH.Hg.0g
      zero-on-later-image = PT.rec (E.TH.Hg.is-set _ _) λ { (v , equal) →
        sym class-value ∙ Equal.At.class-independent P.W.window representative (πAbMap a U.i₃ .fst v)
          (sym equal ∙ map-compose a U.i₂ U.i₃ v)
        ∙ cong E.TH.class (E.TH.cycle≡ {x = E.layer-cycle (πAbMap a U.i₃ .fst v)} {y = E.TH.Zg.0g}
          (Shifted.Sequence.boundary-forward-zero U.i₃ b v)) ∙ IsGroupHom.pres1 (E.TH.classHom .snd) }
