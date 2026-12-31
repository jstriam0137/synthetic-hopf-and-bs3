{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMLoopEntry where

-- Decode a path between suspended entries once. Replacing the
-- initial path then acts by an ordinary loop on the input class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-equivalence)
open import PointwiseAdem using (E)
open import SuspendedProjectiveClass using (K)
import EMTrackOrigin

module Over (k : ℕ) (L : Type) (equiv : E (suc (suc k)) ≃ L) where
  module A = EMTrackOrigin.At k using (n; A; B; δ; turn; across)
  open A using (n; B)
  open A public using (turn)
  d = suc n
  up : B → L
  up = fst equiv
  abstract
    down : L → B
    down = invEq equiv
    lifts : (x : B) → down (up x) ≡ x
    lifts = retEq equiv
    lands : (y : L) → up (down y) ≡ y
    lands = secEq equiv
  PathTo : B → L → Type
  PathTo a y = a ≡ down y
  decode : {a : B} {y : L} → up a ≡ y → PathTo a y
  decode {a} p = sym (lifts a) ∙ cong down p
  code : {a b : B} → a ≡ b → a ≡ b → E n
  code = A.δ
  route : {x a : B} {y : L} → x ≡ a → PathTo a y → up x ≡ y
  route {y = y} h p = cong up (h ∙ p) ∙ lands y
  action : (x : B) → E n → up x ≡ up x
  action x a = cong up (turn x a)

  abstract
    same : {a : B} {y : L} (p : PathTo a y) → code p p ≡ pt (K n)
    same p = EMTrackOrigin.At.zero k p
    pass : {x a : B} {y : L} (h : x ≡ a) (p q : PathTo a y) (t : E n) → code p q ≡ t →
      action x t ∙ route {x} {a} {y} h q ≡ route {x} {a} {y} h p
    pass {x} {y = y} h p q t e = assoc (action x t) (cong up (h ∙ q)) s
      ∙ cong (_∙ s) (sym (cong-∙ up (turn x t) (h ∙ q)) ∙ cong (cong up) (A.across h p q t e))
      where
      s : up (down y) ≡ y
      s = lands y

module Slot (k : ℕ) = Over k (typ (Ω (K (suc (suc (suc k)))))) (cup-loop-equivalence (suc (suc k)))
