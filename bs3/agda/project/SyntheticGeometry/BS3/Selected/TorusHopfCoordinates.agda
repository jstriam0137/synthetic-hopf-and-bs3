{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.TorusHopfCoordinates where

-- The joined path phases are the actual fibers of truncation of the
-- selected Hopf base.  Flattening, phase transport and relabeling retain
-- the literal original Hopf projection, including every meridian.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Transport using (substInPathsR)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.Polar.CircleTruncation as Circle
import SyntheticGeometry.BS3.Selected.TranslatedHopf as Translated
import SyntheticGeometry.BS3.Selected.CircleCoordinates as CC
import SyntheticGeometry.BS3.Selected.HopfProjection as Original
import SyntheticGeometry.BS3.Selected.ProjectiveHopfWeyl as Hopf
open import SyntheticGeometry.BS3.Selected.HopfStage

K : Type₀
K = Circle.Coefficient C
point : K
point = Circle.coefficient-point C
K∙ : Pointed₀
K∙ = K , point
Phase : K → Type₀
Phase k = point ≡ k
Fiber : K → Type₀
Fiber k = J.join (Phase k) (Phase k)

private
  positive = Circle.circle-unit (C , C-point) PT.∣ circle-coordinate .fst ∣₁
abstract
  phase-coordinate : (C , C-point) ≃∙ (Phase point , refl)
  phase-coordinate = compEquiv (positive .fst)
    (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))) , cong sym (positive .snd)

  phase-coordinate-value : (c : C) → phase-coordinate .fst .fst c
    ≡ sym (Circle.meridian C c ∙ sym (Circle.meridian C C-point))
  phase-coordinate-value c = refl

  phase-coordinate-mult : (a b : C)
    → phase-coordinate .fst .fst (multiply a b)
      ≡ phase-coordinate .fst .fst a ∙ phase-coordinate .fst .fst b
  phase-coordinate-mult = CC.Coordinates.product K∙ phase-coordinate

translated-phase : (k : K) → C → Phase k → Phase k
translated-phase k c u = phase-coordinate .fst .fst c ∙ u
left : (k : K) (c : C) → isEquiv (translated-phase k c)
left k c = compPathlEquiv (phase-coordinate .fst .fst c) .snd
right : (k : K) (u : Phase k) → isEquiv (λ c → translated-phase k c u)
right k u = compEquiv (phase-coordinate .fst) (compPathrEquiv u) .snd

module At (k : K) where
  module H = Translated.Bundle C (Phase k) (translated-phase k) (left k) (right k)
    using (Family; total; projection)
  Paths : S.Susp C → Type₀
  Paths b = Tr.∣ b ∣ₕ ≡ k
  private
    meridian = Circle.meridian C
    m₀ = meridian C-point
    cancels : (c : C) (u : Phase k)
      → sym (meridian c) ∙ u ≡ sym m₀ ∙ (phase-coordinate .fst .fst c ∙ u)
    cancels c u = sym
      (cong (sym m₀ ∙_) (cong (_∙ u) (phase-coordinate-value c ∙ symDistr (meridian c) (sym m₀)))
        ∙ cong (sym m₀ ∙_) (sym (assoc m₀ (sym (meridian c)) u))
        ∙ assoc (sym m₀) m₀ (sym (meridian c) ∙ u)
        ∙ cong (_∙ (sym (meridian c) ∙ u)) (lCancel m₀)
        ∙ sym (lUnit (sym (meridian c) ∙ u)))

  phase-to-paths : (b : S.Susp C) → H.Family b → Paths b
  phase-to-paths S.north u = u
  phase-to-paths S.south u = sym m₀ ∙ u
  phase-to-paths (S.merid c i) = ua→
    {e = translated-phase k c , left k c}
    {B = λ i → Paths (S.merid c i)}
    {f₀ = idfun (Phase k)} {f₁ = sym m₀ ∙_}
    (λ u → toPathP (substInPathsR (meridian c) u ∙ cancels c u)) i

  phase-total : (b : S.Susp C) → H.Family b ≃ Paths b
  phase-total b .fst = phase-to-paths b
  phase-total S.north .snd = idIsEquiv _
  phase-total S.south .snd = compPathlEquiv (sym m₀) .snd
  phase-total (S.merid c i) .snd = isProp→PathP
    {B = λ i → isEquiv (phase-to-paths (S.merid c i))}
    (λ _ → isPropIsEquiv _) (idIsEquiv _) (compPathlEquiv (sym m₀) .snd) i

  joined-phase : Fiber k ≃ fiber (Tr.∣_∣ₕ {A = S.Susp C} {n = 4}) k
  joined-phase = compEquiv (invEquiv H.total) (Σ-cong-equiv-snd phase-total)

  preserves-base : (z : Fiber k) → joined-phase .fst z .fst ≡ H.projection z
  preserves-base z = refl

private
  module Relabel = Translated.Relabel C C multiply
    (λ c → Original.Complex.H.left c .snd) (λ c → Original.Complex.H.right c .snd)
    (Phase point) (phase-coordinate .fst) (translated-phase point) (left point) (right point)
    phase-coordinate-mult using (projection; module Source)

joined-phase-preserves-projection : (z : QuaternionicSpace)
  → At.joined-phase point .fst (J.join→ (phase-coordinate .fst .fst) (phase-coordinate .fst .fst) z) .fst
    ≡ Original.Complex.projection z
joined-phase-preserves-projection z = Relabel.projection z
  ∙ Relabel.Source.projection-picture z ∙ sym (Original.Complex.projection-picture z)

surface : Σ K Fiber ≃ S.Susp C
surface = compEquiv (Σ-cong-equiv-snd At.joined-phase)
  (invEquiv (Fib.totalEquiv (Tr.∣_∣ₕ {A = S.Susp C} {n = 4})))

projection-at : (x : S₊ 3)
  → surface .fst (point , J.join→ (phase-coordinate .fst .fst) (phase-coordinate .fst .fst)
      (invEq (join-circles-sphere3 .fst) x)) ≡ Hopf.eta x
projection-at x = joined-phase-preserves-projection (invEq (join-circles-sphere3 .fst) x)
