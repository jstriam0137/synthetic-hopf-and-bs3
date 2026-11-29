{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.SignedCarrierMotion where

-- Transport the complete selected carrier motion from the actual
-- canonical two-point swap to Boolean negation.  The original sweep,
-- the two pole calibrations and all four square edges travel together.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.ProjectivePoles as Poles
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges

Info : (Bool → Bool) → Type₀
Info f = Σ ((q : Jn.join Bool Bool) → Jn.join→ f f q ≡ q)
  (λ h → (i : Bool) → h (Jn.inl i) ≡ Jn.push (f i) i ∙ sym (Jn.push i i))

module Profile (f : Bool → Bool) (sign : f ≡ not) (input : Info f) (B : Type₀) where
  Q = Jn.join Bool B
  Y = Jn.join Bool Q
  X : (Bool → Bool) → Y → Y
  X g = Jn.join→ g (Jn.join→ g (λ b → b))
  sweep : (x : Y) → X f x ≡ x
  sweep = Sweep.Motion.sweep Bool f (input .fst) B
  move : (x : Y) → X not x ≡ x
  move x = cong (λ g → X g x) (sym sign) ∙ sweep x
  via : (g : Bool → Bool) (i : Bool) → X g (Jn.inl i) ≡ Jn.inl i
  via g i = Jn.push (g i) (Jn.inl i) ∙ sym (Jn.push i (Jn.inl i))
  selected-pole : (i : Bool) → sweep (Jn.inl i) ≡ via f i
  selected-pole i = Poles.Motion.left Bool f (input .fst) B i i (input .snd i)
  moved-pole : (i : Bool) → move (Jn.inl i) ≡ via not i
  moved-pole i = cong (cong (λ g → X g (Jn.inl i)) (sym sign) ∙_) (selected-pole i)
    ∙ Square→compPath (λ k j → via (sign (~ k)) i j)
    ∙ sym (rUnit (via not i))
  at-north : sym (move (Jn.inl true)) ≡ U.arc (Jn.inl true)
  at-north = cong sym (moved-pole true)
    ∙ symDistr (Jn.push false (Jn.inl true)) (sym (Jn.push true (Jn.inl true)))
  mirror : Q → Q
  mirror = Jn.join→ not (λ b → b)
  raw : (q : Q) → R.Oriented (sym (move (Jn.inl true))) (move (Jn.inl false))
    (U.arc q) (sym (cong (X not) (U.arc q)))
  raw q i j = move (U.arc q j) (~ i)
  native : (q : Q) → R.Oriented (U.arc (Jn.inl true)) (U.arc (Jn.inl false))
    (U.arc q) (U.arc (mirror q))
  native q = Edges.change at-north (moved-pole false) refl
    (cong sym (U.arc-flip mirror q)) (raw q)

module Literal (input : Info not) (B : Type₀) = Profile not refl input B

signed : (f : Bool → Bool) (sign : f ≡ not) (input : Info f)
  (B : Type₀) (q : Jn.join Bool B)
  → Profile.native f sign input B q
    ≡ Literal.native (subst Info sign input) B q
signed f sign input B q = J
  (λ f p → (input : Info f) → Profile.native f (sym p) input B q
    ≡ Literal.native (subst Info (sym p) input) B q)
  (λ input → cong (λ t → Literal.native t B q) (sym (transportRefl input)))
  (sym sign) input

actual-input : Info U.Actual.flip
actual-input = U.Actual.A.sweep false , (λ i → refl)
literal-input : Info not
literal-input = subst Info (U.Transverse.sign Bool) actual-input

actual-native : (q : Jn.join Bool Bool)
  → U.Transverse.native Bool q ≡ Literal.native literal-input Bool q
actual-native = signed U.Actual.flip (U.Transverse.sign Bool) actual-input Bool
