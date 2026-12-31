{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodShift where

-- An additive map in a bounded window, commuting with squares.
-- The two uses below are pullback and the shifted fibre boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; isProp≤; ≤-+ˡ)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open Sq using (SqRed⁺; SqRed⁺-natural)
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsTerms using (H; module At)
import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Layer
import StableFiberCohomology as Exact

Operation : (r D : ℕ) (X Y : Pointed₀) → Type
Operation r D X Y = (d : ℕ) → d ≤ D → AbGroupHom (H X d) (H Y (r + d))

Commutes : {r D : ℕ} {X Y : Pointed₀} → Operation r D X Y → Type
Commutes {r} {D} {X} {Y} map = (d i : ℕ) (a : d ≤ D) (b : d + i ≤ D) (x : fst (H X d)) →
  fst (At.R.embed Y (r + (d + i))) (fst (map (d + i) b) (SqRed⁺ d i x))
  ≡ fst (At.T.Sq Y i) (fst (At.R.embed Y (r + d)) (fst (map d a) x))

Shift : (r D : ℕ) (X Y : Pointed₀) → Type
Shift r D X Y = Σ[ f ∈ Operation r D X Y ] Commutes {r} {D} {X} {Y} f

pull : {X Y : Pointed₀} (f : X →∙ Y) (D : ℕ) → Shift 0 D Y X
fst (pull f D) d h = coHomHom∙ d f
snd (pull {X} f D) d i a b x = cong (fst (At.R.embed X (d + i))) (SqRed⁺-natural d i f x)
  ∙ At.R.square X d i (fst (coHomHom∙ {G = ℤ/2} d f) x)

module Boundary (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
  (source : isConnected (2 + n) (typ A)) (target : isConnected (3 + n) (typ B)) where
  module E = Exact.At n f source target
  module R (d : ℕ) (t : suc d ≤ E.limit) = E.Range ℤ/2 d t

  module AtBound (D : ℕ) (bound : suc D ≤ E.limit) where
    private
      ok : (d : ℕ) → d ≤ D → suc d ≤ E.limit
      ok d h = ≤-trans (≤-+ˡ {k = 1} h) bound

    connects : Shift 1 D E.F B
    fst connects d h = R.δ d (ok d h)
    snd connects d i a b x = cong (fst (At.R.embed B (suc (d + i))))
      (sym (retEq (fst high) (fst U.δ (SqRed⁺ d i x))) ∙ cong (invEq (fst high)) proof
        ∙ retEq (fst high) (SqRed⁺ (suc d) i (fst L.δ x)))
      ∙ At.R.square B (suc d) i (fst L.δ x)
      where
      module L = R d (ok d a)
      module U = R (d + i) (ok (d + i) b)
      high = U.High.iso
      proof : U.High.pull (fst U.δ (SqRed⁺ d i x)) ≡
        U.High.pull (SqRed⁺ (suc d) i (fst L.δ x))
      proof = U.boundary (SqRed⁺ d i x) ∙ sym (Sq.Connecting.Sq-connecting E.p d i x)
        ∙ cong (SqRed⁺ (suc d) i) (sym (L.boundary x))
        ∙ sym (SqRed⁺-natural (suc d) i (Layer.Evaluation.E.evaluation f) (fst L.δ x))

module On {r D : ℕ} {X Y : Pointed₀} (F : Shift r D X Y) where
  private module U = At X using (module R)
  private module V = At Y using (module R; module T)

  raw : (d : ℕ) (w : Word) (a : d ≤ D) (b : Reduced.output d w ≤ D) (x : fst (H X d)) →
    fst (V.R.embed (r + Reduced.output d w)) (fst (fst F (Reduced.output d w) b) (U.R.reduced-word d w x))
    ≡ V.R.Words.evaluate w (fst (V.R.embed (r + d)) (fst (fst F d a) x))
  raw d [] a b x = cong (λ z → fst (V.R.embed _) (fst (fst F d z) x)) (isProp≤ b a)
  raw d (i ∷ w) a b x = snd F (Reduced.output d w) i (≤-trans ≤SumLeft b) b (U.R.reduced-word d w x)
    ∙ cong (fst (V.T.Sq i)) (raw d w a (≤-trans ≤SumLeft b) x)

  word : (d : ℕ) (w : Word) (a : d ≤ D) (x : fst (H X d)) (m : ℕ) →
    Reduced.output d w ≡ m → (b : m ≤ D) (y : fst (H X m)) →
    fst (U.R.embed m) y ≡ U.R.Words.evaluate w (fst (U.R.embed d) x) →
    fst (V.R.embed (r + m)) (fst (fst F m b) y)
    ≡ V.R.Words.evaluate w (fst (V.R.embed (r + d)) (fst (fst F d a) x))
  word d w a x m = J (λ m _ → (b : m ≤ D) (y : fst (H X m)) →
    fst (U.R.embed m) y ≡ U.R.Words.evaluate w (fst (U.R.embed d) x) →
    fst (V.R.embed (r + m)) (fst (fst F m b) y)
    ≡ V.R.Words.evaluate w (fst (V.R.embed (r + d)) (fst (fst F d a) x))) λ b y h →
      cong (λ z → fst (V.R.embed _) (fst (fst F _ b) z))
        (U.R.faithful _ _ _ (h ∙ sym (U.R.word-agrees d w x))) ∙ raw d w a b x
