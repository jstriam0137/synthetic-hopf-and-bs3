{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbePartialCalibration where

-- The single calibration test on D and a reference U. A vanishing
-- joint reading on the cofiber compares normalized values across
-- two matched realizations, without choosing an operation.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base

private module Measurement where
  -- The corrected operation on two matched probes. All primary
  -- classes on the base disappear after testing the two generators.

  private module ProbeMask where
    -- The partial operation is the original six-coordinate construction
    -- with its unused fourth coordinate replaced by zero.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Bool using (Bool)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import AdamsTerms using (H; module At)
    open import SuspendedProjectiveClass using (K)
    open IsGroupHom

    open import AdamsStage using (Spots; module State)
    open import StableProfiles using (P3)
    open import TwentyRelativeDomain using (Q)
    import PartialFifthStage as Partial
    import TwentyRelativeMatch as Match

    module On (Y : Pointed₀) (r : Spots Q 41 Y) where
      module A = Partial.Along Y r using (q; projection; next; module At-map)
      rows : Spots Q 41 Y
      fst (rows i) y = fst A.q y i
      snd (rows i) t = snd A.q t i

      abstract
        r₀ : rows (0 , tt) ≡ r (0 , tt)
        r₀ = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 46) refl
        r₁ : rows (1 , tt) ≡ r (1 , tt)
        r₁ = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl
        r₂ : rows (2 , tt) ≡ r (2 , tt)
        r₂ = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl
        r₃ : rows (3 , tt) ≡ r (3 , tt)
        r₃ = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl
        r₅ : rows (5 , tt) ≡ r (5 , tt)
        r₅ = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl

    module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X) where
      open Match.Over l X o using (Y; m; module Pair)
      module Given (r s : Spots Q 41 Y) (θ : Y →∙ Y) (h : Pair.Matches r s θ) where
        module A = On Y r using (rows; r₀; r₁; r₂; r₃; r₅)
        module B = On Y s using (rows; r₀; r₁; r₂; r₃; r₅)
        private
          module R = Pair.Matches r s θ h using (fold; projection; row0; row1; row2; row3; row5)
          module V = AbGroupStr (snd (H Y 63))
          abstract
            same : (d : ℕ) {a b c e : Y →∙ K d} →
              a ≡ b → ∣ b ∘∙ θ ∣₂ ≡ ∣ c ∣₂ → e ≡ c → ∣ a ∘∙ θ ∣₂ ≡ ∣ e ∣₂
            same d p q z = cong (λ j → ∣ j ∘∙ θ ∣₂) p ∙ q ∙ cong ∣_∣₂ (sym z)
            last : Match.Either {Y} ∣ B.rows (5 , tt) ∘∙ θ ∣₂ ∣ A.rows (5 , tt) ∣₂
              (SqRed⁺ 60 3 ∣ m ∣₂)
            last = subst2 (λ a b → Match.Either {Y} a b (SqRed⁺ 60 3 ∣ m ∣₂))
              (cong (λ j → ∣ j ∘∙ θ ∣₂) (sym B.r₅)) (cong ∣_∣₂ (sym A.r₅)) R.row5

        abstract
          matched : Pair.Matches A.rows B.rows θ
          matched = record
            { projection = R.projection
            ; fold = R.fold
            ; row0 = same 46 B.r₀ R.row0 A.r₀
            ; row1 = same 53 B.r₁ R.row1 A.r₁
            ; row2 = same 55 B.r₂ R.row2 A.r₂
            ; row3 = same 60 B.r₃ R.row3 A.r₃
            ; row4 = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl)
            ; row5 = last }

  private module ProbeMaskedKernel where
    -- Only a single square of the erased coordinate can contribute
    -- to the H⁶³ reading on a partial lift.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import AdamsTerms using (H; module At)
    open import SuspendedProjectiveClass using (K)
    open IsGroupHom

    open import Cubical.Algebra.Group.Morphisms using (isInKer)
    open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
    open import AdamsStage using (Spots; module State)
    open import TwentyRelativeDomain using (Q)
    open import TwentyRelativeStage using (module M)
    import PartialFifthStage as Partial
    open import SteenrodCoefficient using (module Window)
    import SingleEMBasis

    private
      slot : (i : M.Idx) → typ (K 61) → typ (M.factors i)
      slot (4 , tt) x = x
      slot i _ = pt (M.factors i)
      ι : K 61 →∙ M.L
      fst ι x i = slot i x
      snd ι t (0 , tt) = pt (K 46)
      snd ι t (1 , tt) = pt (K 53)
      snd ι t (2 , tt) = pt (K 55)
      snd ι t (3 , tt) = pt (K 60)
      snd ι t (4 , tt) = pt (K 61)
      snd ι t (5 , tt) = pt (K 63)
      module N = Functor ℤ/2 63 using (compose; homotopy)
      module D = Window 60 2 using (all; on-point; u)

    module On (Y : Pointed₀) (r : Spots Q 41 Y) where
      module A = Partial.Along Y r using (q; projection; next)
      module S = State.S Q 41 Y r using (q)
      q = r (4 , tt)
      s = SqRed⁺ 61 2 ∣ q ∣₂
      module Given {U : Pointed₀} (p : U →∙ Y) (x : U →∙ A.next) (first : A.projection ∘∙ x ≡ p)
        {Z : AbGroup ℓ-zero} (α : AbGroupHom (H U 63) Z)
        (test : isInKer α (coHomFun∙ 63 p s)) where
        private
          module J = AbGroupStr (snd Z)
          pull : AbGroupHom (H (K 61) 63) Z
          pull = compGroupHom (coHomHom∙ 63 (q ∘∙ p)) α
          path : (u : typ U) → fst (A.q ∘∙ p) u ≡ pt M.L
          path u = cong (fst A.q) (cong (λ j → fst j u) (sym first)) ∙ snd (fst x u)
          same : (u : typ U) → fst (S.q ∘∙ p) u ≡ fst (ι ∘∙ (q ∘∙ p)) u
          same u j (0 , tt) = path u j (0 , tt)
          same u j (1 , tt) = path u j (1 , tt)
          same u j (2 , tt) = path u j (2 , tt)
          same u j (3 , tt) = path u j (3 , tt)
          same u j (4 , tt) = fst q (fst p u)
          same u j (5 , tt) = path u j (5 , tt)

          abstract
            square : isInKer pull (SqRed⁺ 61 2 D.u)
            square = cong (fst α) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)) ∙ test

            kills : (z : fst (H (K 61) 63)) → isInKer pull z
            kills = D.all (SingleEMBasis.Window.generate 60 2 (58 , refl))
              (λ z → isInKer pull z) (λ _ → J.is-set _ _) (pres1 (snd pull))
              (λ a b h k → pres· (snd pull) a b ∙ cong₂ J._+_ h k ∙ J.+IdL _)
              (cong (fst pull) (sym (D.on-point (2 ∷ []) refl) ∙ transportRefl (SqRed⁺ 61 2 D.u)) ∙ square , tt)

        abstract
          check : (z : fst (H M.L 63)) → isInKer α (coHomFun∙ 63 p (coHomFun∙ 63 S.q z))
          check z = cong (fst α) (N.compose p S.q z ∙ N.homotopy (S.q ∘∙ p) (ι ∘∙ (q ∘∙ p)) same z
            ∙ sym (N.compose (q ∘∙ p) ι z)) ∙ kills (coHomFun∙ 63 ι z)

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import AdamsStage using (Spots; module State)
  open import AdamsTerms using (H; module At)
  open import AdamsContraction using (module Maps)
  open import StableProfiles using (P2; P3; R3; R4)
  open import TwentyRelativeDomain hiding (K)
  open import TwentyRelativeEvaluation using (module J)
  import TwentyRelativeRestriction as Restrict
  import TwentyRelativeStage as Stage
  import BinarySubspace as Sub
  open IsGroupHom

  import StableFiberCohomology as ExactFiber
  import PartialFifthOperation as Operation

  open import Cubical.Data.Unit using (tt)
  import TwentyRelativeSpan as Generation
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  import TwentyRelativeCoordinates as Read
  import TwentyRelativeDefect as Joint
  import TwentyRelativeMatch as Match
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open Generation using (module Old)
  open Stage using (module M)

  module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (g : AbGroupHom (H Old.L 63) (H J.L 64))
    (law : Maps.Realizes (Old.strand 21) (J.strand 21) R4 g)
    (exact : (x : fst (H J.L 64)) → isInKer (State.read P3 42 X o 21) x → isInIm g x)
    (v : Stage.At.Realization l X o ready presented) where
    module A = Operation.Over l X o ready presented v using (Observation; q; projection; next)
    module B = Restrict.Over l X o ready presented using (integral)

    module C = On l X o using (next)
    module D = ExactFiber.At.Range 40 A.q (isConnectedSubtr 42 1 (Stage.At.W.E.connected l X o ready presented))
      M.connected ℤ/2 63 (18 , refl) using (δ; module D; boundary; module High)

    open Read.Over l X o ready presented using (m; t)
    module Proof = Read.Over l X o ready presented using (top; integral)
    private
      module G = Generation.Over.Given l X o ready presented g law exact v using (span)
      module V₀ = Stage.At.Given.O l X o ready presented v using (read)
      module E = Exact.Functor ℤ/2 63

    module AtProbe {U : Pointed₀} (p : U →∙ C.next) (x : U →∙ A.next)
      (first : A.projection ∘∙ x ≡ p)
      (zero : coHomFun∙ 62 p (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62)
      {Z : AbGroup ℓ-zero} (α : AbGroupHom (H U 63) Z)
      (top : isInKer α (coHomFun∙ 63 p (SqRed⁺ 60 3 ∣ m ∣₂)))
      (bottom : isInKer α (coHomFun∙ 63 p ∣ t ∣₂))
      (fourth : isInKer α (coHomFun∙ 63 p (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂))) where

      private
        K = Sub.pull (Sub.kernelOf {V = Z} α) (coHomHom∙ {G = ℤ/2} 63 p)
        abstract
          check : (z : fst (H M.L 63)) → Sub.has K (fst (V₀.read 21) z)
          check = ProbeMaskedKernel.On.Given.check C.next (λ i → fst (v i)) p x first α fourth

      abstract
        kills : (z : fst (H C.next 63)) → isInKer α (coHomFun∙ 63 p z)
        kills = G.span K (subst (Sub.has K) (sym Proof.top) top)
          (subst (Sub.has K) (sym Proof.integral) bottom) check

      module AtSecond (v′ : Stage.At.Realization l X o ready presented)
        (θ : C.next →∙ C.next)
        (h : Match.Over.Pair.Matches l X o (λ i → fst (v i)) (λ i → fst (v′ i)) θ)
        (y : U →∙ Operation.Over.next l X o ready presented v′)
        (second : Operation.Over.projection l X o ready presented v′ ∘∙ y ≡ θ ∘∙ p) where
        module A′ = Operation.Over l X o ready presented v′ using (Observation; q; projection; next)
        module Mask = ProbeMask.Over.Given l X o (λ i → fst (v i)) (λ i → fst (v′ i)) θ h
          using (module A; module B; matched)
        module Pair = Joint.On.AtPair l X o Mask.A.rows Mask.B.rows θ Mask.matched p zero x y first second
          using (values; module Difference; module Observed)
        open Pair.Difference public using (Tracks; obtain)

        private
          module D′ = ExactFiber.At.Range 40 A′.q
            (isConnectedSubtr 42 1 (Stage.At.W.E.connected l X o ready presented))
            M.connected ℤ/2 63 (18 , refl) using (boundary; module High)
        module Measured (e : A.Observation) (e′ : A′.Observation) where
          open Pair.Observed.AtTest (fst e)
            (cong D.High.pull (sym (snd e)) ∙ D.boundary (fst e)) (fst e′)
            (cong D′.High.pull (sym (snd e′)) ∙ D′.boundary (fst e′)) α kills public using (joint; agree)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import AdamsContraction using (module Maps)
open import StableProfiles using (P2; P3; R3; R4)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module J)
import TwentyRelativeStage as Stage
import BinarySubspace as Sub
open IsGroupHom

import PartialFifthOperation as Operation
open import Cubical.Data.Unit using (tt)
import TwentyRelativeSpan as Generation
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import TwentyRelativeCoordinates as Read
import TwentyRelativeMatch as Match
import RelativeFifthRow as Row
import RelativeWedgeFunctional as Wedge
open import Cubical.Data.Sigma using (_×_)
open Generation using (module Old)
open Stage using (module M)

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (g : AbGroupHom (H Old.L 63) (H J.L 64))
  (law : Maps.Realizes (Old.strand 21) (J.strand 21) R4 g)
  (exact : (x : fst (H J.L 64)) → isInKer (State.read P3 42 X o 21) x → isInIm g x)
  (v v′ : Stage.At.Realization l X o ready presented) where
  module A = Operation.Over l X o ready presented v using (Observation; q; projection; next)
  module B = Operation.Over l X o ready presented v′ using (Observation; q; projection; next)
  open Read.Over l X o ready presented using (m; t)
  module C = On l X o using (next)
  Y = C.next
  module MatchPair = Match.Over.Pair l X o (λ i → fst (v i)) (λ i → fst (v′ i))

  module Inputs {D U : Pointed₀} (χ : AbGroupHom (H U 63) (H D 63))
    (θ : Y →∙ Y) (h : MatchPair.Matches θ)
    (x : D →∙ A.next) (y : D →∙ B.next)
    (j : U →∙ A.next) (k : U →∙ B.next)
    (same : B.projection ∘∙ y ≡ θ ∘∙ (A.projection ∘∙ x))
    (ref : B.projection ∘∙ k ≡ θ ∘∙ (A.projection ∘∙ j))
    (d₂ : coHomFun∙ 62 (A.projection ∘∙ x) (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62)
    (u₂ : coHomFun∙ 62 (A.projection ∘∙ j) (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62)
    (top : coHomFun∙ 63 (A.projection ∘∙ x) (SqRed⁺ 60 3 ∣ m ∣₂)
      ≡ fst χ (coHomFun∙ 63 (A.projection ∘∙ j) (SqRed⁺ 60 3 ∣ m ∣₂)))
    (bottom : coHomFun∙ 63 (A.projection ∘∙ x) ∣ t ∣₂
      ≡ fst χ (coHomFun∙ 63 (A.projection ∘∙ j) ∣ t ∣₂))
    (fourth : coHomFun∙ 63 (A.projection ∘∙ x) (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂)
      ≡ fst χ (coHomFun∙ 63 (A.projection ∘∙ j) (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂))) where
    module V = Wedge.On D U χ using (α; module A; module Probe)
    module W = V.A
    module RowD = Row.On W.W using (Tracks; read)
    private
      p = A.projection ∘∙ x
      q = A.projection ∘∙ j
      module P = V.Probe p q using (clear; kills; r)
      module F = V.Probe x j using (detects; kills; r; value)
      module G = V.Probe y k using (detects; kills; r; value)
      module Compare = Measurement.Over.AtProbe.AtSecond l X o ready presented g law exact v
        P.r F.r (W.natural A.projection x j)
        (P.clear 62 (SqRed⁺ 60 2 ∣ m ∣₂) d₂ u₂) V.α
        (P.kills (SqRed⁺ 60 3 ∣ m ∣₂) top) (P.kills ∣ t ∣₂ bottom)
        (P.kills (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂) fourth) v′ θ h
        G.r (W.change B.projection y k θ p q same ref) using (Tracks; obtain; module Measured)

    open Compare public using (Tracks; obtain)
    Normal : RowD.Tracks → Type
    Normal z = isInKer V.α (RowD.read z)
    module AtReading (e : A.Observation) (e′ : B.Observation) where
      private module H₀ = AbGroupStr (snd (H D 63))
      Left = coHomFun∙ 63 x (fst e) ≡ fst χ (coHomFun∙ 63 j (fst e))
      Right = coHomFun∙ 63 y (fst e′) ≡ fst χ (coHomFun∙ 63 k (fst e′))

      abstract
        -- The sum also records the change when the readings disagree.
        balance : (z : RowD.Tracks) → Tracks z →
          (coHomFun∙ 63 x (fst e) H₀.+ fst χ (coHomFun∙ 63 j (fst e))) H₀.+
            (coHomFun∙ 63 y (fst e′) H₀.+ fst χ (coHomFun∙ 63 k (fst e′))) ≡ fst V.α (RowD.read z)
        balance z u = cong₂ H₀._+_ (sym (F.value (fst e))) (sym (G.value (fst e′)))
          ∙ Compare.Measured.joint e e′ z u

        iff : (z : RowD.Tracks) → Tracks z → Normal z → (Left → Right) × (Right → Left)
        iff z u n = (λ a → G.detects (fst e′) (sym equal ∙ F.kills (fst e) a)) ,
          (λ a → F.detects (fst e) (equal ∙ G.kills (fst e′) a))
          where
          equal : fst V.α (coHomFun∙ 63 F.r (fst e)) ≡ fst V.α (coHomFun∙ 63 G.r (fst e′))
          equal = Compare.Measured.agree e e′ z u n
