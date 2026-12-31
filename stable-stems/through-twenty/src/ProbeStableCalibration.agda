{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeStableCalibration where

-- Compare both cohomological readings on the actual tower.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base

import BinaryFrames
import AdamsTerms

private module ReferenceReading where
  -- D has no terms in the four lower degrees. Therefore the joint
  -- condition on D ∨ U is a single vanishing test on U.

  private module Naturality where
    -- The four terms of the fifth reading commute with pullback.
    -- Thus only the reference side can affect the calibration.
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
    open IsGroupHom using (pres·; pres1)

    open import RelativeFifthRow using (H; module On)

    module Pull {X Y : Pointed₀} (f : X →∙ Y) where
      module A = On X
      module B = On Y using (Tracks; read; tracks)
      private
        module V = AbGroupStr (snd (H X 63))
        module W = AbGroupStr (snd (H Y 63))
        g = coHomFun∙ {G = ℤ/2} 63 f
        sq : (n i : ℕ) (a : fst (H Y n)) {b : fst (H X n)} → b ≡ coHomFun∙ n f a →
          SqRed⁺ n i b ≡ coHomFun∙ (n + i) f (SqRed⁺ n i a)
        sq n i a q = cong (SqRed⁺ n i) q ∙ sym (SqRed⁺-natural n i f a)

        ⊕ : {a b : fst (H X 63)} {c d : fst (H Y 63)} →
          a ≡ g c → b ≡ g d → a V.+ b ≡ g (c W.+ d)
        ⊕ {c = c} {d} e h = cong₂ V._+_ e h ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} 63 f)) c d)

      down : B.Tracks → A.Tracks
      down (B.tracks a b c d) = A.tracks (coHomFun∙ 45 f a) (coHomFun∙ 54 f b)
        (coHomFun∙ 59 f c) (coHomFun∙ 62 f d)

      abstract
        reads : (t : B.Tracks) → A.read (down t) ≡ g (B.read t)
        reads (B.tracks a b c d) = ⊕ (sq 62 1 d refl) (⊕ (sq 59 4 c refl)
          (⊕ (sq 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 b)) (sq 55 2 (SqRed⁺ 54 1 b) (sq 54 1 b refl)))
          (⊕ (sq 55 8 (SqRed⁺ 54 1 b) (sq 54 1 b refl))
          (⊕ (sq 51 12 (SqRed⁺ 45 6 a) (sq 45 6 a refl))
             (sq 48 15 (SqRed⁺ 45 3 a) (sq 45 3 a refl))))))

    module Zero (X : Pointed₀) where
      private
        module R = On X using (read; tracks)
        module V = AbGroupStr (snd (H X 63))
        sq : (n i : ℕ) {b : fst (H X n)} → b ≡ 0ₕ∙ n → SqRed⁺ n i b ≡ 0ₕ∙ (n + i)
        sq n i e = cong (SqRed⁺ n i) e ∙ pres1 (snd (SqRed⁺Hom {A = X} n i))
        ⊕ : {a b : fst (H X 63)} → a ≡ V.0g → b ≡ V.0g → a V.+ b ≡ V.0g
        ⊕ e h = cong₂ V._+_ e h ∙ V.+IdL _

      abstract
        zero : R.read (R.tracks (0ₕ∙ 45) (0ₕ∙ 54) (0ₕ∙ 59) (0ₕ∙ 62)) ≡ 0ₕ∙ 63
        zero = ⊕ (sq 62 1 refl) (⊕ (sq 59 4 refl)
          (⊕ (sq 57 6 (sq 55 2 (sq 54 1 refl)))
          (⊕ (sq 55 8 (sq 54 1 refl))
          (⊕ (sq 51 12 (sq 45 6 refl))
             (sq 48 15 (sq 45 3 refl))))))

  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import ThreeCellNormalized using (D; η₆₀; r)
  open import RelativeFifthRow using (H; module On)
  import RelativeWedgeFunctional as Wedge
  import MooreEtaNuSupport

  module At (U : Pointed₀) (χ : AbGroupHom (H U 63) (H D 63)) where
    module A = Wedge.On D U χ using (α; module A)
    module W = A.A using (W; left; right)
    module V = On W.W using (Tracks; read)
    module T = On U using (Tracks; read)
    private
      module E = On D using (module Tracks; read; tracks)
      module L = Naturality.Pull W.left using (down; reads)
      module R = Naturality.Pull W.right using (down; reads)
      module B = AbGroupStr (snd (H D 63))
      module S = MooreEtaNuSupport.On η₆₀ r using (module A; middle)
    restrict : V.Tracks → T.Tracks
    restrict = R.down

    abstract
      off : (t : V.Tracks) → E.read (L.down t) ≡ 0ₕ∙ 63
      off t = cong E.read (λ i → E.tracks (S.A.small 43 (14 , refl) (a₀ t) i)
        (S.A.small 52 (5 , refl) (a₂ t) i) (S.A.small 57 (0 , refl) (a₃ t) i)
        (S.middle (a₅ t) i)) ∙ Naturality.Zero.zero D
        where
        a₀ : V.Tracks → fst (H D 45)
        a₀ = λ z → E.Tracks.at₀ (L.down z)
        a₂ : V.Tracks → fst (H D 54)
        a₂ = λ z → E.Tracks.at₂ (L.down z)
        a₃ : V.Tracks → fst (H D 59)
        a₃ = λ z → E.Tracks.at₃ (L.down z)
        a₅ : V.Tracks → fst (H D 62)
        a₅ = λ z → E.Tracks.at₅ (L.down z)

      reference : (t : V.Tracks) → fst A.α (V.read t) ≡ fst χ (T.read (restrict t))
      reference t = cong₂ B._+_ (sym (L.reads t) ∙ off t)
        (cong (fst χ) (sym (R.reads t))) ∙ B.+IdL _

open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import ThreeCellNormalized using (D; η₆₀; r)
open import ThreeCellLines using (third)
open import StableTower using (T₁₂; x₃; module Step₄)
open import RelativeFifthRow using (H; module On)
import StableTimeline
import MooreEtaNuSupport
import TwentyRelativeCoordinates as Read
import TwentyRelativeStage as Stage
import ProbePartialCalibration as Theory
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import PartialFifthOperation as Partial
import RelativeFifthSquares as Adem
open IsGroupHom using (pres1)

module Zero (U : Pointed₀) (χ : AbGroupHom (H U 63) (H D 63)) {Y : Pointed₀}
  (m : fst (H Y 60)) (p : D →∙ Y) (q : U →∙ Y)
  (u : coHomFun∙ 62 q (SqRed⁺ 60 2 m) ≡ 0ₕ∙ 62) where
  abstract
    d : coHomFun∙ 62 p (SqRed⁺ 60 2 m) ≡ 0ₕ∙ 62
    d = MooreEtaNuSupport.On.middle η₆₀ r _
    third-agrees : coHomFun∙ 63 p (SqRed⁺ 60 3 m) ≡ fst χ (coHomFun∙ 63 q (SqRed⁺ 60 3 m))
    third-agrees = null p d ∙ sym (cong (fst χ) (null q u) ∙ pres1 (snd χ))
      where
      null : {A : Pointed₀} (f : A →∙ Y) → coHomFun∙ 62 f (SqRed⁺ 60 2 m) ≡ 0ₕ∙ 62
        → coHomFun∙ 63 f (SqRed⁺ 60 3 m) ≡ 0ₕ∙ 63
      null {A} f n = cong (coHomFun∙ 63 f) (Adem.On.third Y m)
        ∙ SqRed⁺-natural 62 1 f (SqRed⁺ 60 2 m) ∙ cong (SqRed⁺ 62 1) n
        ∙ pres1 (snd (SqRed⁺Hom {A = A} 62 1))

module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (t₃; t₄; X₃; o₃)
  private
    ready = fst (snd (snd (x₃ t₃)))
    presented = snd (snd (snd (x₃ t₃)))
    module R = Stage.At false X₃ o₃ ready presented using (Realization)
    module S = Step₄.M.At (x₃ t₃) (snd t₄) using (exact; module L)
  open Read.Over false X₃ o₃ ready presented using (m; t)

  module For (v v′ : R.Realization) where
    module C = Theory.Over false X₃ o₃ ready presented (S.L.M.map 21 (11 , refl))
      (S.L.Real.realizes 21 (11 , refl)) (S.exact 21 (11 , refl)) v v′
      using (module MatchPair; Y; module Inputs)
    open C using (Y; module MatchPair)
    private
      module A = Partial.Over false X₃ o₃ ready presented v
        using (module A; Agreement; Observation; next; projection; read; square; ι)
      module B = Partial.Over false X₃ o₃ ready presented v′
        using (module A; Agreement; Observation; next; projection; read; square; ι)

    module Inputs {U : Pointed₀} (χ : AbGroupHom (H U 63) (H D 63))
      (θ : Y →∙ Y) (h : MatchPair.Matches θ)
      (x : D →∙ A.A.S.next) (y : D →∙ B.A.S.next)
      (j : U →∙ A.next) (k : U →∙ B.next)
      (same : B.A.S.projection ∘∙ y ≡ θ ∘∙ (A.A.S.projection ∘∙ x))
      (ref : B.projection ∘∙ k ≡ θ ∘∙ (A.projection ∘∙ j))
      (u₂ : coHomFun∙ 62 (A.projection ∘∙ j) (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62)
      (bottom : coHomFun∙ 63 (A.A.S.projection ∘∙ x) ∣ t ∣₂ ≡ third)
      (base : fst χ (coHomFun∙ 63 (A.projection ∘∙ j) ∣ t ∣₂) ≡ third)
      (bit : isInKer χ (coHomFun∙ 63 (A.projection ∘∙ j)
        (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂))) where
      private
        u = A.ι ∘∙ x
        u′ = B.ι ∘∙ y
        abstract
          first : A.projection ∘∙ u ≡ A.A.S.projection ∘∙ x
          first = sym (∘∙-assoc A.projection A.ι x) ∙ cong (_∘∙ x) A.square
          second : B.projection ∘∙ u′ ≡ B.A.S.projection ∘∙ y
          second = sym (∘∙-assoc B.projection B.ι y) ∙ cong (_∘∙ y) B.square
          δ : coHomFun∙ 63 (A.projection ∘∙ u) (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂) ≡ 0ₕ∙ 63
          δ = SqRed⁺-natural 61 2 (A.projection ∘∙ u) ∣ fst (v (4 , tt)) ∣₂
            ∙ cong (SqRed⁺ 61 2)
              (cong (λ p → coHomFun∙ 61 p ∣ fst (v (4 , tt)) ∣₂) first
              ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61)
                (funExt λ z i → snd (fst x z) i (4 , tt))))
            ∙ pres1 (snd (SqRed⁺Hom {A = D} 61 2))
        module Z = Zero U χ ∣ m ∣₂ (A.projection ∘∙ u) (A.projection ∘∙ j) u₂ using (d; third-agrees)
        module L = C.Inputs χ θ h u u′ j k
          (second ∙ same ∙ cong (θ ∘∙_) (sym first)) ref Z.d u₂ Z.third-agrees
          (cong (λ p → coHomFun∙ 63 p ∣ t ∣₂) first ∙ bottom ∙ sym base) (δ ∙ sym bit)
          using (Tracks; obtain; module AtReading)
        module E = ReferenceReading.At U χ using (restrict; reference; module V)
      path : B.projection ∘∙ (B.ι ∘∙ y) ≡ θ ∘∙ (A.projection ∘∙ (A.ι ∘∙ x))
      path = second ∙ same ∙ cong (θ ∘∙_) (sym first)
      open L public using (Tracks; obtain)
      open E public using (restrict)
      module AtReading (a : A.A.Observation) (a′ : B.A.Observation)
        (e : A.Observation) (e′ : B.Observation) (p : A.Agreement a e) (q : B.Agreement a′ e′) where
        private module H₀ = AbGroupStr (snd (H D 63))
        Left = coHomFun∙ 63 x (fst a) ≡ fst χ (coHomFun∙ 63 j (fst e))
        Right = coHomFun∙ 63 y (fst a′) ≡ fst χ (coHomFun∙ 63 k (fst e′))
        abstract
          balance : (z : E.V.Tracks) → Tracks z →
            (coHomFun∙ 63 x (fst a) H₀.+ fst χ (coHomFun∙ 63 j (fst e))) H₀.+
              (coHomFun∙ 63 y (fst a′) H₀.+ fst χ (coHomFun∙ 63 k (fst e′))) ≡ fst χ (On.read U (restrict z))
          balance z r = cong₂ H₀._+_
            (cong (H₀._+ fst χ (coHomFun∙ 63 j (fst e))) (sym (A.read a e p x)))
            (cong (H₀._+ fst χ (coHomFun∙ 63 k (fst e′))) (sym (B.read a′ e′ q y)))
            ∙ L.AtReading.balance e e′ z r ∙ E.reference z

          iff : (z : E.V.Tracks) → Tracks z → isInKer χ (On.read U (restrict z))
            → (Left → Right) × (Right → Left)
          iff z r n = BinaryFrames.ZeroSum.paired (H D 63) (AdamsTerms.At.red-two D 63)
            (coHomFun∙ 63 x (fst a)) (fst χ (coHomFun∙ 63 j (fst e)))
            (coHomFun∙ 63 y (fst a′)) (fst χ (coHomFun∙ 63 k (fst e′))) (balance z r ∙ n)
