{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeNinthLift where

-- The ninth equation need only agree up to the kernel of the
-- character in degree 63. Insert that change before the others.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeNinthReading where
  -- Translate a section by a class in degree 63 with vanishing
  -- character. All readings and the low observation survive.
  open import Cubical.Data.Bool using (false)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.HLevels
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (coordinates)
  import TwentyRelativeDomain
  open import ProbeNinthAction using (Z)
  import ProbeNinthAction
  import LiftedTrackReading
  import MarkedLowStage
  import HighParameterObservation
  import SingleEMBasis
  import SteenrodCoefficient
  open import Cubical.Homotopy.Connected using (isConnected)

  private
    module O = SteenrodCoefficient.Window 62 0 using (on-point; u; zero-on)
    abstract
      connected : isConnected 61 (typ Z)
      connected = isConnectedSubtr 61 3 (isConnectedEM 63)

      silent : {X : Pointed₀} (χ : AbGroupHom (H X 63) Scalars) (z : X →∙ Z)
        → fst χ ∣ z ∣₂ ≡ false → (x : fst (H Z 63)) → fst χ (coHomFun∙ 63 z x) ≡ false
      silent χ z e = O.zero-on (SingleEMBasis.Window.generate 62 0 (62 , refl)) (compGroupHom (coHomHom∙ 63 z) χ)
        (cong (λ x → fst χ (coHomFun∙ 63 z x))
          (sym (O.on-point [] refl) ∙ transportRefl O.u)
          ∙ cong (fst χ) (cong ∣_∣₂ (∘∙-idʳ z)) ∙ e , tt)

  module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
    module C = TwentyRelativeDomain.On false X o using (module F; next)
    module For {M : Pointed₀} (r : C.next →∙ M)
        (cf : isConnected 42 (typ (fiber∙ r))) (level : isOfHLevel 65 (typ M)) where
      F = fiber∙ r
      p : F →∙ C.next
      p = fst , refl
      module H₀ = ProbeNinthAction.On C.F.q using (left; right; act; axis)
      open MarkedLowStage.Over X o using (low; cut)
      base : typ F → typ (fiber∙ low)
      base y = fst cut (fst y)
      module With (raised : Σ[ x ∈ (Z →∙ F) ] (p ∘∙ x ≡ H₀.axis)) where
        private
          null : (x : typ Z) → fst r (H₀.act (pt C.next) x) ≡ pt M
          null x = cong (fst r) (H₀.right x ∙ sym (funExt⁻ (cong fst (snd raised)) x))
            ∙ snd (fst (fst raised) x)
        module Action = LiftedTrackReading.Along r H₀.act H₀.left cf (isConnectedSubtr 60 1 connected) level null
          using (axis; action; module A; module At-map)
        private
          module V = HighParameterObservation.At (fiber∙ low) F Z base connected
            (λ y z → fst Action.action (y , z)) Action.A.unit (λ _ _ → refl) (λ _ → refl)
            using (module Given)
        module On {W : Pointed₀} (χ : AbGroupHom (H W 63) Scalars)
            (cw : isConnected 42 (typ W))
            (f : W →∙ F) (z : W →∙ Z)
            (bit : fst χ ∣ z ∣₂ ≡ false) where
          module D = Action.At-map cw f z using (shifted; stable)
          open D public using (shifted)
          abstract
            stable : (a : fst (H F 63))
              → fst χ (coHomFun∙ 63 shifted a) ≡ fst χ (coHomFun∙ 63 f a)
            stable a = D.stable χ a (silent χ z bit (coHomFun∙ 63 Action.axis a))

          module Low (D : typ (fiber∙ low) → Type) (level-D : (x : typ (fiber∙ low)) → isOfHLevel 61 (D x))
              (π : (y : typ F) → D (base y)) where
            abstract
              preserve : (w : typ W) → π (fst shifted w) ≡ π (fst f w)
              preserve w = sym (substRefl {B = D} (π (fst shifted w)))
                ∙ V.Given.value D level-D π (fst f w) (fst z w)

open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open ST using (∣_∣₂)
open IsGroupHom
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

open import StableProfiles using (P2; P3; R3)
open import AdamsStage using (Spots; module State)
import ProbeUpperRestriction
import ProbeUpperAxis as J
import TwentyRelativeStage as Stage
open import Cubical.Foundations.HLevels
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import TwentyRelativeColumn using (module E)
open import PartialFifthRow using (module M)

private
  abstract
    factors : (i : M.Idx) → isOfHLevel 65 (typ (M.factors i))
    factors (0 , _) = isOfHLevelPlus 17 (hLevelEM ℤ/2 46)
    factors (1 , _) = isOfHLevelPlus 10 (hLevelEM ℤ/2 53)
    factors (2 , _) = isOfHLevelPlus 8 (hLevelEM ℤ/2 55)
    factors (3 , _) = isOfHLevelPlus 3 (hLevelEM ℤ/2 60)
    factors (4 , _) = isOfHLevelPlus 2 (hLevelEM ℤ/2 61)
    factors (5 , _) = isOfHLevelPlus 0 (hLevelEM ℤ/2 63)
    level : isOfHLevel 65 (typ M.L)
    level = isOfHLevelΠ 65 factors
import EMTrackClass
import EMTrackSplitting
import ProbeNinthAction

import ProbeHighLift
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
import MarkedLowStage
import FibreLiftTracks
import ProbeEighthReading
module Over (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : Stage.At.Realization false X o ready presented) where
  module A = ProbeUpperRestriction.Over X o ready presented v
    using (module C; module S; a₄; a₅)
  module C = A.C
  module S = A.S
  private module T₁ = ProbeNinthAction.On C.F.q using (Core; axis; module Along)
  module D = ProbeEighthReading.Over X o using (Hit; module Axis)
  Y = C.next
  F = S.next
  proj = S.projection
  open MarkedLowStage.Over X o using (low; cut)
  Base = fiber∙ low
  base : typ F → typ Base
  base y = fst cut (fst y)
  route : (y y′ : typ Y) → T₁.Core y y′ → fst cut y ≡ fst cut y′
  route y y′ m i = fst (fst m i) , λ j → snd m (0 , tt) tt i j , snd m (1 , tt) tt i j
  private
    abstract
      cy : isConnected 43 (typ Y)
      cy = Stage.At.W.E.connected false X o ready presented
      cf : isConnected 42 (typ F)
      cf = connected-sigma {A = typ Y} {B = λ y → fst S.q y ≡ pt M.L} 42
        (isConnectedSubtr 42 1 cy) (λ y → isConnectedPath 42 M.connected (fst S.q y) (pt M.L))
      exists : T.∥ S.At-map.Result (K 63) T₁.axis ∥₁
      exists = ProbeUpperRestriction.Over.Full.raised X o ready presented v
        (K 63) (const∙ _ _) (const∙ _ _) (const∙ _ _) (const∙ _ _) (idfun∙ _)
        (pres1 (snd (SqRed⁺Hom {A = K 63} 62 1)))

  module At-map (hit : D.Hit) (U : Pointed₀) (cu : isConnected 42 (typ U))
      (χ : AbGroupHom (H U 63) Scalars)
      (bock : (x : fst (H U 62)) → fst χ (SqRed⁺ 62 1 x) ≡ false)
      (third : (x : fst (H U 60)) → fst χ (SqRed⁺ 60 3 x) ≡ false)
      (integral : (x : fst (H U 62)) → SqRed⁺ 62 1 x ≡ 0ₕ∙ 63 →
        T.∥ Σ[ u ∈ (U →∙ J.I.Z) ] ∣ J.I.s ∘∙ u ∣₂ ≡ x ∥₁)
      (g g′ : U →∙ Y) (section : FibreLiftTracks.At.Section S.q g) where
    f : U →∙ F
    f = FibreLiftTracks.At.map S.q g section

    reading : (u : U →∙ Y) → Bool
    reading u = fst χ (coHomFun∙ 63 u (SqRed⁺ 61 2 A.a₄))
    Aligned = (x : typ U) → T₁.Core (fst g x) (fst g′ x)

    module Next = FibreLiftTracks.At S.q g′ using (Section; Null; Base; map; base)
    path : Aligned → (x : typ U) → base (fst f x) ≡ fst cut (fst g′ x)
    path m x = route (fst g x) (fst g′ x) (m x)
    module Axis (match : Aligned) where
      module J₉ (x : typ U) = T₁.Along (fst g x) (fst g′ x) (match x) using (z; p; p′; align)
      module E₉ = EMTrackClass.At ℤ/2 62 using (class; pointed)
      Quiet = fst χ (EMTrackClass.At.On.difference ℤ/2 62 U J₉.p J₉.p′) ≡ false
    module Given (match : Aligned) (quiet : Axis.Quiet match) (fifth : coHomFun∙ 63 g′ A.a₅ ≡ 0ₕ∙ 63)
        (bit : reading g ≡ false) (bit′ : reading g′ ≡ false)
        (L : typ Base → Type) (level-L : (x : typ Base) → isOfHLevel 61 (L x))
        (π : (y : typ F) → L (base y)) where
      Keeps : Next.Section → Type
      Keeps h = (x : typ U) → PathP (λ i → L (path match x i))
        (π (fst f x)) (π (fst (Next.map h) x))
      Result = Σ[ h ∈ Next.Section ] Keeps h ×
        ((a : fst (H F 63)) → fst χ (coHomFun∙ 63 (Next.map h) a) ≡ fst χ (coHomFun∙ 63 f a))
      open Axis match using (module J₉; module E₉)
      private
        Root = J₉.z (pt U) ≡ pt (K 63)
        abstract
          point : T.∥ Root ∥₁
          point = inhabited (isConnectedPath 1 (isConnectedSubtr 2 62 (isConnectedEM 63)) _ _)
          killed : (s : Root) → fst χ ∣ (J₉.z , s) ∣₂ ≡ false
          killed s = cong (fst χ) (sym (E₉.pointed U (J₉.z , s))
            ∙ cong (E₉.class U) (funExt λ x → EMTrackSplitting.Over.reverse 62 (J₉.p′ x) (J₉.p x)))
            ∙ quiet

        module Apply (r : S.At-map.Result (K 63) T₁.axis) (s : Root) where
          module V = ProbeNinthReading.Over.For.With.On X o S.q cf level r
            χ cu f (J₉.z , s) (killed s) using (shifted; module Low; stable)
          module Low = V.Low L level-L π using (preserve)

          g₀ : U →∙ Y
          g₀ = (λ x → fst (fst V.shifted x)) , cong fst (snd V.shifted)
          section₀ : FibreLiftTracks.At.Section S.q g₀
          section₀ = (λ x → snd (fst V.shifted x)) , λ i → snd (snd V.shifted i)
          abstract
            carries : (z : fst (H Y 63)) → fst χ (coHomFun∙ 63 g₀ z) ≡ fst χ (coHomFun∙ 63 g z)
            carries z = cong (fst χ) (Functor.homotopy ℤ/2 63 g₀ (proj ∘∙ V.shifted) (λ _ → refl) z
              ∙ sym (Functor.compose ℤ/2 63 V.shifted proj z))
              ∙ V.stable (coHomFun∙ 63 proj z)
              ∙ cong (fst χ) (Functor.compose ℤ/2 63 f proj z
                ∙ Functor.homotopy ℤ/2 63 (proj ∘∙ f) g (λ _ → refl) z)
          module D₀ = ProbeHighLift.Over.At-map.Given X o ready presented v
            hit U cu χ bock third integral g₀ g′ section₀ J₉.align fifth
            (carries (SqRed⁺ 61 2 A.a₄) ∙ bit) bit′ L level-L π using (Result; obtain)

          abstract
            join : D₀.Result → Result
            join (h , p , q) = h , (λ x → sym (Low.preserve x) ◁ p x) , λ a → q a ∙ V.stable a

      abstract
        obtain : T.∥ Result ∥₁
        obtain = T.rec T.squash₁ (λ r → T.rec T.squash₁ (λ s → T.map
          (Apply.join r s) (Apply.D₀.obtain r s)) point) exists
