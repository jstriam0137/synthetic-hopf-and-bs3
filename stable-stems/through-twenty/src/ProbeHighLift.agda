{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeHighLift where

-- Transfer a partial section over a specified alignment, preserving
-- a low observation over exactly its prescribed path, and all degree
-- 63 readings. The output is a section on the new base map itself.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeHighReading where
  -- Lift the action that preserves the low tracks. The same action
  -- respects every low observation over the projection to those tracks.
  open import Cubical.Data.Bool using (false)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.HLevels
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (P; coordinates)
  import TwentyRelativeDomain
  open import ProbeUpperAxis using (Z; p₆; module I)
  open import TwentyRelativeColumn using (module E)

  import ProbeUpperAxis
  import ProbeEighthReading
  import LiftedTrackReading
  import ProbeHighAction
  import MarkedLowStage
  import HighParameterObservation
  import SingleEMBasis
  open import Cubical.Homotopy.Connected using (isConnected)
  open import SteenrodCoefficient using (module B)

  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  private
    High : Pointed₀ → Type
    High X = isConnected 61 (typ X)
    abstract
      combine : (A B : Pointed₀) → High A → High B → High (Product∙ A B)
      combine A B c d = connected-sigma {A = typ A} {B = λ _ → typ B} 61 c (λ _ → d)
      connected : High Z
      connected = combine I.Z ProbeUpperAxis.D (isConnectedSubtr 61 2 (isConnectedKn 61))
        (combine (K 60) ProbeUpperAxis.A (isConnectedEM 60)
          (combine (K 62) (K 63) (isConnectedSubtr 61 2 (isConnectedEM 62))
            (isConnectedSubtr 61 3 (isConnectedEM 63))))

  module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
    module A = ProbeEighthReading.Over X o using (Hit; module At-map; module C; module Axis)

    module For {M : Pointed₀} (r : A.C.next →∙ M)
        (cf : isConnected 42 (typ (fiber∙ r))) (level : isOfHLevel 65 (typ M)) where
      F = fiber∙ r
      p : F →∙ A.C.next
      p = fst , refl
      module H₀ = ProbeHighAction.On A.C.F.q using (left; right; act)
      open MarkedLowStage.Over X o using (low; cut)
      base : typ F → typ (fiber∙ low)
      base y = fst cut (fst y)
      module With (raised : Σ[ x ∈ (Z →∙ F) ] (p ∘∙ x ≡ A.Axis.j)) where
        private
          null : (x : typ Z) → fst r (H₀.act (pt A.C.next) x) ≡ pt M
          null x = cong (fst r) (H₀.right x ∙ sym (funExt⁻ (cong fst (snd raised)) x))
            ∙ snd (fst (fst raised) x)
        module Action = LiftedTrackReading.Along r H₀.act H₀.left cf ProbeUpperAxis.connected level null
          using (axis; action; module A; module At-map)
        private
          module L = A.At-map r level Action.axis H₀.right using (obtain; vanish)
          module V = HighParameterObservation.At (fiber∙ low) F Z base connected
            (λ y z → fst Action.action (y , z)) Action.A.unit (λ _ _ → refl) (λ _ → refl)
            using (module Given)
        module On {W : Pointed₀} (χ : AbGroupHom (H W 63) Scalars)
            (cw : isConnected 42 (typ W))
            (bock : (x : fst (H W 62)) → fst χ (SqRed⁺ 62 1 x) ≡ false)
            (third : (x : fst (H W 60)) → fst χ (SqRed⁺ 60 3 x) ≡ false)
            (f : W →∙ F) (z : W →∙ Z)
            (bit : fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ p₆ ∘∙ z ∣₂)) ≡ false) where
          module D = Action.At-map cw f z using (shifted; stable)
          open D public using (shifted)
          private
            module R = ProbeUpperAxis.At-map.Given χ
              (SingleEMBasis.Window.generate 59 3 (56 , refl))
              (SingleEMBasis.Window.generate 61 1 (60 , refl))
              (SingleEMBasis.Window.generate 62 0 (62 , refl)) bock third z bit using (vanishes)

          abstract
            stable : A.Hit → (a : fst (H F 63))
              → fst χ (coHomFun∙ 63 shifted a) ≡ fst χ (coHomFun∙ 63 f a)
            stable h a = T.rec (B.is-set _ _) (λ u →
              D.stable χ a (R.vanishes (fst u) (fst (snd u))
                (coHomFun∙ 63 Action.axis a) (L.vanish u a))) (L.obtain h)

          module Low (D : typ (fiber∙ low) → Type) (level-D : (x : typ (fiber∙ low)) → isOfHLevel 61 (D x))
              (π : (y : typ F) → D (base y)) where
            abstract
              preserve : (w : typ W) → π (fst shifted w) ≡ π (fst f w)
              preserve w = sym (substRefl {B = D} (π (fst shifted w)))
                ∙ V.Given.value D level-D π (fst f w) (fst z w)

private module ProbeUpperState where
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool using (false)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open ST using (∣_∣₂)
  open IsGroupHom
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

  -- The two equal readings force precisely the two equations
  -- needed to lift the high-track correction.
  open import StableProfiles using (P2; P3; R3)
  open import AdamsStage using (Spots; module State)
  import ProbeUpperRestriction as Restrict
  import TwentyRelativeStage as Stage
  import ProbeUpperAlignment
  import ProbeUpperTurns
  import LoopTrackSum

  module Over (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (v : Stage.At.Realization false X o ready presented) where
    module A = Restrict.Over X o ready presented v

    module L = ProbeUpperAlignment.On A.C.F.q using (module For; Aligned)
    Y = A.C.next
    module Along {U : Pointed₀} (cu : isConnected 42 (typ U))
        (χ : AbGroupHom (H U 63) Scalars) (g g′ : U →∙ Y)
        (agree : (x : typ U) → L.Aligned (fst g x) (fst g′ x))
        (pick : L.For.Pick g g′ agree) where
      module D = ProbeUpperTurns.Compare.At-map.Chosen A.C.F.q g g′ agree pick using (a; b; c; d₀; turns)
      module P = A.On U D.a D.b D.c D.d₀ using (module A; fifth; fourth; j)
      module J = LoopTrackSum.Along A.C.F.q U 40 cu P.A.v g using (formula; shift)
      private
        module N = Functor ℤ/2 63 using (homotopy)
        module M = AbGroupStr (snd (H U 63))
        module F = AbGroupStr (snd Scalars)
        sq : {Z : Pointed₀} → fst (H Z 61) → fst (H Z 63)
        sq = SqRed⁺ 61 2
        h = sq A.a₄
        abstract
          after : (w : fst (H Y 63)) → coHomFun∙ 63 g′ w ≡
            coHomFun∙ 63 g w M.+ coHomFun∙ 63 P.j w
          after w = sym (N.homotopy J.shift g′ D.turns w) ∙ J.formula 63 (17 , refl) w

      abstract
        closed : coHomFun∙ 63 g A.a₅ ≡ M.0g → coHomFun∙ 63 g′ A.a₅ ≡ M.0g →
          SqRed⁺ 62 1 ∣ D.a ∣₂ ≡ M.0g
        closed e f = sym P.fifth ∙ sym (M.+IdL _)
          ∙ cong (M._+ coHomFun∙ 63 P.j A.a₅) (sym e) ∙ sym (after A.a₅) ∙ f

        bit : fst χ (coHomFun∙ 63 g h) ≡ false → fst χ (coHomFun∙ 63 g′ h) ≡ false →
          fst χ (sq (SqRed⁺ 60 1 ∣ D.b ∣₂)) ≡ false
        bit e f = cong (fst χ) (sym (SqRed⁺-natural 61 2 P.j A.a₄ ∙ cong sq P.fourth))
          ∙ sym (F.+IdL _) ∙ cong (F._+ fst χ (coHomFun∙ 63 P.j h)) (sym e)
          ∙ sym (pres· (snd χ) (coHomFun∙ 63 g h) (coHomFun∙ 63 P.j h))
          ∙ cong (fst χ) (sym (after h)) ∙ f

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; Sq⁺∙)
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
    closed : SqRed⁺ 62 1 ∣ J.I.s ∘∙ J.p₅ ∣₂ ≡ 0ₕ∙ 63
    closed = sym (SqRed⁺-natural 62 1 J.p₅ ∣ J.I.s ∣₂)
      ∙ cong (coHomFun∙ 63 J.p₅) (J.I.gap (Sq⁺∙ 62 1 ∘∙ J.I.s))
      ∙ pres1 (snd (coHomHom∙ 63 J.p₅))

open import Cubical.Foundations.Isomorphism using (Iso)
import ProbeUpperAlignment
import ProbeUpperTurns
import ProbeHighAction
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
  private module T₁ = ProbeUpperAlignment.On C.F.q using (module For; Aligned)
  module D = ProbeEighthReading.Over X o using (Hit; module Axis)
  Y = C.next
  F = S.next
  proj = S.projection
  open MarkedLowStage.Over X o using (low; cut)
  Base = fiber∙ low
  base : typ F → typ Base
  base y = fst cut (fst y)
  route : (y y′ : typ Y) → T₁.Aligned y y′ → fst cut y ≡ fst cut y′
  route y y′ m i = fst (fst m i) , λ j → snd m (0 , tt) tt i j , snd m (1 , tt) tt i j
  private
    abstract
      cy : isConnected 43 (typ Y)
      cy = Stage.At.W.E.connected false X o ready presented
      cf : isConnected 42 (typ F)
      cf = connected-sigma {A = typ Y} {B = λ y → fst S.q y ≡ pt M.L} 42
        (isConnectedSubtr 42 1 cy) (λ y → isConnectedPath 42 M.connected (fst S.q y) (pt M.L))
      exists : T.∥ S.At-map.Result J.Z D.Axis.j ∥₁
      exists = ProbeUpperRestriction.Over.On.raised X o ready presented v J.Z
        (J.I.s ∘∙ J.p₅) J.p₆ J.p₇ J.p₈ closed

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
    Aligned = (x : typ U) → T₁.Aligned (fst g x) (fst g′ x)

    module Next = FibreLiftTracks.At S.q g′ using (Section; Null; Base; map; base)
    path : Aligned → (x : typ U) → base (fst f x) ≡ fst cut (fst g′ x)
    path m x = route (fst g x) (fst g′ x) (m x)
    module Given (match : Aligned) (fifth : coHomFun∙ 63 g′ A.a₅ ≡ 0ₕ∙ 63)
        (bit : reading g ≡ false) (bit′ : reading g′ ≡ false)
        (L : typ Base → Type) (level-L : (x : typ Base) → isOfHLevel 61 (L x))
        (π : (y : typ F) → L (base y)) where
      Keeps : Next.Section → Type
      Keeps h = (x : typ U) → PathP (λ i → L (path match x i))
        (π (fst f x)) (π (fst (Next.map h) x))
      Result = Σ[ h ∈ Next.Section ] Keeps h ×
        ((a : fst (H F 63)) → fst χ (coHomFun∙ 63 (Next.map h) a) ≡ fst χ (coHomFun∙ 63 f a))
      private
        abstract
          first : coHomFun∙ 63 g A.a₅ ≡ 0ₕ∙ 63
          first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 63)
            (funExt λ x i → snd (fst f x) i (5 , tt)))
        module P = T₁.For g g′ match using (Pick; exists)
        module Chosen (pick : P.Pick) where
          module R = ProbeUpperTurns.Compare.At-map.Chosen C.F.q g g′ match pick
            using (a; b; module Match)
          module B = ProbeUpperState.Over.Along X o ready presented v cu χ g g′ match pick
            using (closed; bit)
          module Apply (u : U →∙ J.I.Z) (eq : J.I.s ∘∙ u ≡ R.a)
              (raised : S.At-map.Result J.Z D.Axis.j) where
            module Z = ProbeHighAction.On.From.Match C.F.q g g′ match pick u eq using (z; module At)
            abstract
              mask : fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ J.p₆ ∘∙ Z.z ∣₂)) ≡ false
              mask = cong (λ z → fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ z ∣₂)))
                (→∙Homogeneous≡ (isHomogeneousEM 60) refl) ∙ B.bit bit bit′
            module V = ProbeHighReading.Over.For.With.On X o S.q cf level raised
              χ cu bock third f Z.z mask using (shifted; stable; module Low)
            module Low = V.Low L level-L π using (preserve)
            private
              fibres : typ Y → Type
              fibres y = fst S.q y ≡ pt M.L
              n : Next.Null
              n x = subst fibres (Z.At.arrives x) (snd (fst V.shifted x))
              reach : (e : Next.Base n) (x : typ U) → fst V.shifted x ≡ fst (Next.map (n , e)) x
              reach e x = ΣPathP (Z.At.arrives x ,
                subst-filler fibres (Z.At.arrives x) (snd (fst V.shifted x)))
              abstract
                keeps : (e : Next.Base n) → Keeps (n , e)
                keeps e x = sym (Low.preserve x) ◁ cong π (reach e x)
                readings : (e : Next.Base n) (a : fst (H F 63)) →
                  fst χ (coHomFun∙ 63 (Next.map (n , e)) a) ≡ fst χ (coHomFun∙ 63 f a)
                readings e a = cong (fst χ) (sym (Functor.homotopy ℤ/2 63 V.shifted
                  (Next.map (n , e)) (reach e) a)) ∙ V.stable hit a
            abstract
              makes : T.∥ Result ∥₁
              makes = T.map (λ e → (n , e) , keeps e , readings e)
                (Next.base (isConnectedSubtr 3 40 M.connected) n)

          abstract
            carries : T.∥ Result ∥₁
            carries = T.rec T.squash₁ (λ { (u , path) → T.rec T.squash₁
              (λ eq → T.rec T.squash₁ (Apply.makes u eq) exists)
              (Iso.fun ST.PathIdTrunc₀Iso path) }) (integral ∣ R.a ∣₂ (B.closed first fifth))

      abstract
        obtain : T.∥ Result ∥₁
        obtain = T.rec T.squash₁ Chosen.carries P.exists
